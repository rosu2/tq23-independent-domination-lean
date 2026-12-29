"""Verify both witnesses directly on the torus using Python 3."""
from itertools import combinations, product
from pathlib import Path
import hashlib
import re

source = Path(__file__).with_name("TQ23.lean").read_bytes()
body = source.split(b"-/\n", 1)[1]
if hashlib.sha256(body).hexdigest() != "18c780b9cc21cd52d343969a05d783c1ad5062f16fcda72cc7a91f556212f361":
    raise ValueError("Source body differs from the kernel-checked version")

def check(name):
    raw = body.decode().split("def " + name + " : Finset Square :=", 1)[1].split("}", 1)[0]
    points = [(int(r), int(c)) for r, c in re.findall(r"\((\d+),(\d+)\)", raw)]
    board = set(product(range(23), repeat=2))
    if len(points) != 12 or len(set(points)) != 12 or not set(points) <= board:
        raise ValueError(name)
    rays = {(r,c): {((r + i*t) % 23, (c + j*t) % 23)
                    for i,j in [(1,0),(0,1),(1,1),(1,-1)] for t in range(23)}
            for r,c in points}
    if any(q in rays[p] for p,q in combinations(points, 2)):
        raise ValueError("Conflicting queens")
    if set.union(*rays.values()) != board:
        raise ValueError("Incomplete coverage")
    print(name, "12 queens, 66 nonattacking pairs, 529 covered squares")
    return set(points)

m, d = check("muse"), check("dot")
if {((20-2*(r+c)) % 23, (16+2*(r-c)) % 23) for r,c in m} != d:
    raise ValueError("Image mismatch")
print("Image equality OK")
