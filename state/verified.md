# Verification milestones

Selected milestones for the formal proofs. The times in the table are UTC on 14 December 2026. Short hashes identify the historical proof snapshots used for each check. A source distribution can be checked directly without access to earlier revisions.

| Time | Snapshot | Evidence |
| --- | --- | --- |
| 10:57 | `9233273` | Initial manuscript and compiler checks |
| 11:11 | `5849c0c` | Nine modules and 71 declarations reviewed in the [algebra check](../notes/review/Algebra.md) |
| 11:41 | `1bf67b2` | Four expanded target statements, 147 declarations and nine test cases in the [target review](../notes/review/FormalTargets.md) |
| 12:38 | `267c182` | [Initial-time recovery and the implication from 1.3 to 1.4](../notes/review/InteriorImplication.md) |
| 15:50 | `98e3b81` | Separate build with 14,570 declarations including Theorem 1.4 |
| 16:01 | `5297a68` | Planar tracking and the scalar density review |
| 16:16 | `a9ef8c7` | Both interior results built with 15,938 declarations |
| 17:28 | `b12744f` | Fresh checkout for the joint verification, starting without a build cache |
| 17:52 | `a9ef8c7` | Interior dependency counts and quantifiers checked for Theorem 1.3 |
| 18:30 | `98e3b81` | Theorem 1.4 compared against the joint version. The strengthened response estimate preserved its type |
| 19:22 | `b12744f` | Clean Linux build and repeat check. All 1,505 modules and 16,865 theorem declarations checked |
| 19:23 | `b12744f` | Separate kernel checks of the four final modules |
| 19:24 | `b12744f` | Proof export reproduced byte for byte. Four dependency lists and 62 expanded definitions compared |
| 19:31 | `b12744f` | 17,252 project constants in the union of the four dependency sets |
| 19:32 | `b12744f` | Nanoda checked 82,470 declarations |
| 19:33 | `b12744f` | Kernel replay matched all 21,750 distinct mathematical declarations |
| 19:37 | `b12744f` | Repeated comparison of 305,692 pairs from the environment and export |
| 19:46 | `b12744f` | Lean4Lean checked 79,705 groups. Two sorted verbose logs agreed on every kind and name |

A separate macOS build on 15 December 2026 local time rebuilt all project modules using matching external dependencies. The four project digests, kernel replay and Nanoda results agreed with the Linux records. See the [verification report](acceptance.md) for the scope of each check.
