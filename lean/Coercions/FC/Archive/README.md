# Archive

Earlier standalone FC-style targets kept for their theorems and reusable ideas:

- **`FCsub/`**: System F-sub with explicit coercions, telescope-constrained quantifiers, and head-contractive recursive projections, with preservation, progress, and a sound and complete checker (`lake build FCsub`).
- **`ManySortedFC/`**: static layer of a two-sorted target with type and capture sorts — syntax, checked logical evidence, sound and complete checkers, theory models and maps, consistency models, and a classifier-kind algebra, with no operational semantics (`lake build ManySortedFC`).
- **`All.lean`**: umbrella module importing both libraries (`lake build DotFC`).

Both libraries are default targets and depend on at most `propext` and `Quot.sound`.
