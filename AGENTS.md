# Working on this formalization

Read [the scope](BRIEF.md), [proof guide](notes/AuthorGuide.md) and [verification record](state/acceptance.md) before changing mathematical statements. Preserve the intended quantifiers, the solution concepts and the locked dependencies. Keep manuscript revisions distinct from changes to the formal proof.

Run `bash tools/check.sh` from the repository root. Review the actual types and downstream dependencies of any changed result. Keep proof obligations explicit and distinguish conditional lemmas from closed theorems. Use a separate reviewer for mathematical changes when available.

Keep generated build products, credentials, private correspondence and local logs out of version control. Do not publish, change repository visibility, contact collaborators or push changes without explicit authorization.
