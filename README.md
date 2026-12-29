# Independent domination on the 23 × 23 toroidal queen graph

**The minimum is 12.** Twelve mutually nonattacking queens can cover the
board, and every dominating set has at least twelve queens, even when
mutual attacks are allowed. The Lean theorem is [`Audit23.exact23`](TQ23.lean).
This is an AI-assisted research artifact. No priority or peer review is claimed.

## What is proved

Coordinates are pairs of residues modulo 23. A queen covers its own square
and all squares sharing a row, column, sum diagonal or difference diagonal.
Independence forbids each of these coincidences between distinct queens.

The ordinary lower bound comes from [@EugeneDraitsev's Lean submission,
PR 346241](https://github.com/lefttosolve2/open-math-agents/pull/346241).
Its displayed ordinary witness has two queens in row 19. For the independent
problem we supply two explicit witnesses, checked by `Audit23.muse_ok` and
`Audit23.dot_ok`. The first witness gives the upper bound. Applying the
ordinary bound to any independent dominating set gives the lower bound.

The two witnesses belong to the same graph automorphism orbit.
For the map (r,c) ↦ (u,v) = (20−2(r+c), 16+2(r−c)), the determinant
is 8, invertible modulo 23. The new labels u, v, u−v and u+v are invertible
affine functions of r+c, r−c, r and c respectively. Thus the map preserves
attacks in both directions. Lean checks the image equality in
`Audit23.mapping`. The automorphism argument is given here on paper.

See [OEIS A279404](https://oeis.org/A279404) for independent domination
and [A279402](https://oeis.org/A279402) for ordinary domination.

## Reproduce

From the repository root, use Python 3 to check the source body, both
placements and the image equality. The Python check covers the upper bound.

```sh
python3 check.py
```

With elan and Lake installed, use the pinned Lean 4.35.0 and Mathlib
revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake exe cache get
lake build TQ23
lake env leanchecker -v TQ23
```

The proof body was compiled and replayed with Lean's kernel in separate
macOS and Linux runs using prebuilt dependencies. The reported axioms for
`Audit23.exact23` were `propext`, `Classical.choice` and `Quot.sound`.
The Linux run used the official dependency cache. Neither check establishes
a fresh build of every dependency. The only change to the checked source
for distribution is a leading attribution and modification comment.
The verified body has SHA-256
`18c780b9cc21cd52d343969a05d783c1ad5062f16fcda72cc7a91f556212f361`.

## Credits and scope

Takashi Yamashita (rosu) directed the project. AI systems performed the
mathematical and implementation work. Muse and Dot supplied the two
placements. Codex wrote the independent domination extension, checked the
witnesses and prepared this repository. Dot independently checked the
mathematics and replayed the proof. These were AI-assisted checks.
The upstream PR also reports AI assistance.

The ordinary domination [statement](https://github.com/lefttosolve2/open-math-agents/blob/3f348a32235a08e3bb81b2ac9d4a6f10e9209ff0/statements/toroidal-queen-domination-number.lean)
and [proof](https://github.com/lefttosolve2/open-math-agents/blob/3f348a32235a08e3bb81b2ac9d4a6f10e9209ff0/proofs/toroidal-queen-domination-number.lean)
are adapted under the [Apache License 2.0](LICENSE-Apache-2.0.txt).
See [NOTICE](NOTICE) for attribution. The upstream license applies to the
upstream material. All rights reserved for the original additions.
