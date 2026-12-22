# AI and verification disclosure

A human chose Erdős problem 432, asked for a Lean formalization, directed the
investigation, and helped set up Lean. OpenAI Codex developed the arguments,
wrote and revised the Lean source, ran the local checks, and drafted the
exposition. Its role included mathematical discovery and proof construction.

The local build used Lean and mathlib 4.35.0. The [audit](Audit.lean) prints
the axioms of 17 declarations. The three axioms reported were propext,
Classical.choice and Quot.sound. This check concerns the formal statements
as written. Some other results have additional hypotheses. In particular,
dyadic_many takes a grouped sieve estimate as an explicit argument.

The residue results apply to distinct sums, including when a sum has more
than one representation. They give a necessary condition for recurring large
counts. They do not decide whether that condition is achievable or classify
the possible orders of growth.

This release records no independent human review, third-party proof check,
or assessment of novelty. The [README](README.md) lists mathematical sources
and credits the adapted material. The conversation remains private.
