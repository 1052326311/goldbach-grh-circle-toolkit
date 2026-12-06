# Prime translate omissions

Original contribution by @beigerice, developed with OpenAI GPT-6 in Codex. Released under Apache-2.0.

The [theorem](../../lean/GoldbachCircleToolkit/PrimeTranslateOmissionsKit.lean) combines Mathlib's finite Chinese remainder theorem with a count of exceptional values. It selects a congruence class in which each translated difference is divisible by its assigned prime. At most one value per translate can have that difference equal to the assigned prime itself.

The [worked example](../../lean/Examples/PrimeTranslateOmissionsKitDemo.lean) uses the residue class one modulo four and the single translate two plus a prime. The general theorem uses only standard Lean axioms.
