module

public meta import Lean.Meta.Tactic.Simp
public import Mathlib.Tactic.Basic

/-!
# `PaperLib.Meta.Attributes` — Domain-Partitioned `simp` Attributes

Registers domain-scoped `simp` attributes so canonical normalization rules
stay modular without polluting Mathlib's global `[simp]` discrimination tree.
-/

public meta section

/-- Algebra-domain `simp` attribute. -/
register_simp_attr sr_algebra
/-- Number-theory-domain `simp` attribute. -/
register_simp_attr sr_number_theory
/-- Analysis-domain `simp` attribute. -/
register_simp_attr sr_analysis
/-- Combinatorics-domain `simp` attribute. -/
register_simp_attr sr_combinatorics
/-- Geometry-domain `simp` attribute. -/
register_simp_attr sr_geometry
/-- Probability-domain `simp` attribute. -/
register_simp_attr sr_probability
/-- Logic-domain `simp` attribute. -/
register_simp_attr sr_logic
/-- Theoretical-computer-science-domain `simp` attribute. -/
register_simp_attr sr_tcs
/-- Special-functions-domain `simp` attribute. -/
register_simp_attr sr_special_fn
