module

public import PaperLib.Dynamics.Algebraic.MahlerEntropy
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyLower
import PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyUpper
import PaperLib.Dynamics.Topological.KitchensSchmidt
import PaperLib.Dynamics.Topological.LamCommutativity

/-!
# Algebraic Dynamical Rigidity Pillars

Canonical `PaperLib` theorems for algebraic dynamical systems (all three pillars proved
unconditionally under standard Lean axioms):

1. **Lam's commutativity theorem** (Lam 1970, Theorem 3.2, proved unconditionally under standard
   Lean axioms in `PaperLib.Dynamics.Topological.LamCommutativity`): every connected compact
   Hausdorff topological group admitting a continuous action of a group $G$ by group automorphisms
   that is uniformly expansive is abelian.
2. **Kitchens–Schmidt periodic-point density** (Kitchens–Schmidt 1989, Corollary 7.4, proved
   unconditionally under standard Lean axioms in `PaperLib.Dynamics.Topological.KitchensSchmidt`):
   for every compact metrizable topological group $X$ equipped with a uniformly expansive
   continuous $\mathbb{Z}^d$-action by group automorphisms, the $\mathbb{Z}^d$-periodic points are
   dense in $X$.
3. **Lind–Schmidt–Ward Mahler-measure entropy formula** (Lind–Schmidt–Ward 1990, Theorem 3.1;
   Schmidt 1995, Theorem 18.1, proved unconditionally under standard Lean axioms in
   `PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyUpper` and
   `PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyLower`): for every $d \ge 1$ and nonzero
   integer Laurent polynomial $f \in \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, the
   $\mathbb{Z}^d$-topological entropy of the principal algebraic subshift
   $X_f \subset \mathbb{T}^{\mathbb{Z}^d}$ equals $\log M(f)$.

Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) verifying universal
soundness live in:
- `PaperLib.Dynamics.Algebraic.Expansive` (`not_mul_comm_shiftSpace_perm_fin3`,
  `dense_periodicPts_zd_zero`, `ShiftSpace.dense_periodicPts_zd`).
- `PaperLib.Dynamics.Algebraic.MahlerEntropy`
  (`zdTopologicalEntropy_principalSubshift_monomialZ`,
  `zdTopologicalEntropy_principalSubshift_zero_dim`,
  `zdTopologicalEntropy_principalSubshift_zero_poly_ne`).

## Main declarations

- `PaperLib.Dynamics.mul_comm_of_isUniformlyExpansive`,
  `PaperLib.Dynamics.commGroupOfIsUniformlyExpansive`,
  `PaperLib.Dynamics.add_comm_of_isUniformlyExpansive`,
  `PaperLib.Dynamics.mul_comm_of_isExpansive`: Lam's commutativity theorem (proved unconditionally)
  and corollaries.
- `PaperLib.Dynamics.dense_periodicPts_zd_of_isUniformlyExpansive`,
  `PaperLib.Dynamics.dense_periodicPts_zd_of_isUniformlyExpansive_add`,
  `PaperLib.Dynamics.isSurjunctive_zd_of_isUniformlyExpansive`,
  `PaperLib.Dynamics.isSurjunctive_zd_of_isExpansive`,
  `PaperLib.Dynamics.isSurjunctive_zd_of_isUniformlyExpansive_add`: Kitchens–Schmidt periodic-point
  density theorem (proved unconditionally) and surjunctivity corollaries.
- `PaperLib.Dynamics.zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure`,
  `PaperLib.Dynamics.zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure_all`,
  `PaperLib.Dynamics.zdTopologicalEntropy_principalSubshift_eq_abs_log_mahlerMeasure`,
  `PaperLib.Dynamics.hasFiniteTopologicalEntropy_principalSubshift_of_ne_zero`: Lind–Schmidt–Ward
  Mahler-measure entropy theorem (proved unconditionally) and corollaries.
-/

public section

open Dynamics Filter Function Set Topology UniformSpace

namespace PaperLib.Dynamics

section LamCommutativity

/-- **Lam's commutativity theorem** (Ping-Fun Lam, *On expansive transformation groups*, Trans.
Amer. Math. Soc. **150** (1970), 131–138, Theorem 3.2): let $X$ be a connected compact Hausdorff
topological group equipped with a continuous action of a group $G$ by group automorphisms. If the
action of $G$ on $X$ (with its unique compact Hausdorff uniformity) is uniformly expansive, then $X$
is abelian. -/
theorem mul_comm_of_isUniformlyExpansive
    (G X : Type*) [Group G] [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsUniformlyExpansive G X) (x y : X) :
    x * y = y * x :=
  PaperLib.Dynamics.Topological.mul_comm_of_isUniformlyExpansive G X hexp x y

/-- Commutative group structure promoted from `mul_comm_of_isUniformlyExpansive` on a connected
compact Hausdorff topological group with a uniformly expansive automorphism action. -/
@[expose, implicit_reducible]
def commGroupOfIsUniformlyExpansive
    (G X : Type*) [Group G] [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsUniformlyExpansive G X) : CommGroup X :=
  { ‹Group X› with mul_comm := mul_comm_of_isUniformlyExpansive G X hexp }

/-- Additive form of Lam's commutativity theorem (`mul_comm_of_isUniformlyExpansive`). -/
theorem add_comm_of_isUniformlyExpansive
    (G X : Type*) [Group G] [AddGroup X] [UniformSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [DistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsUniformlyExpansive G X) (x y : X) :
    x + y = y + x := by
  let _ : MulDistribMulAction G (Multiplicative X) :=
    { smul := fun g x ↦ Multiplicative.ofAdd (g • x.toAdd)
      one_smul := fun x ↦ congrArg Multiplicative.ofAdd (one_smul G x.toAdd)
      mul_smul := fun g h x ↦ congrArg Multiplicative.ofAdd (mul_smul g h x.toAdd)
      smul_mul := fun g x y ↦ congrArg Multiplicative.ofAdd (smul_add g x.toAdd y.toAdd)
      smul_one := fun g ↦ congrArg Multiplicative.ofAdd (smul_zero g) }
  have : ContinuousConstSMul G (Multiplicative X) :=
    ⟨fun g ↦ continuous_ofAdd.comp ((continuous_const_smul g).comp continuous_toAdd)⟩
  have : CompactSpace (Multiplicative X) := inferInstanceAs (CompactSpace X)
  have : T2Space (Multiplicative X) := inferInstanceAs (T2Space X)
  have : ConnectedSpace (Multiplicative X) := inferInstanceAs (ConnectedSpace X)
  have hexp' : IsUniformlyExpansive G (Multiplicative X) := by
    obtain ⟨U, hU, hsep⟩ := hexp
    exact ⟨U, hU, fun a b hab ↦ congrArg Multiplicative.ofAdd (hsep a.toAdd b.toAdd hab)⟩
  exact congrArg Multiplicative.toAdd
    (mul_comm_of_isUniformlyExpansive G (Multiplicative X) hexp'
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

/-- Metric expansivity form of Lam's commutativity theorem on compact metric topological groups. -/
theorem mul_comm_of_isExpansive
    (G X : Type*) [Group G] [Group X] [MetricSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [ConnectedSpace X]
    [MulDistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsExpansive G X) (x y : X) :
    x * y = y * x :=
  mul_comm_of_isUniformlyExpansive G X (isExpansive_iff_isUniformlyExpansive.mp hexp) x y

end LamCommutativity

section KitchensSchmidt

/-- **Kitchens–Schmidt periodic-point density theorem** (Bruce Kitchens and Klaus Schmidt,
*Automorphisms of compact groups*, Ergodic Theory Dynam. Systems **9** (1989), 691–735, Corollary
7.4): for every $d \in \mathbb{N}$ and every compact metrizable topological group $X$ equipped with
a continuous action of $\mathbb{Z}^d$ by group automorphisms that is uniformly expansive, the set of
$\mathbb{Z}^d$-periodic points is dense in $X$. -/
theorem dense_periodicPts_zd_of_isUniformlyExpansive
    (d : ℕ) (X : Type*) [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    Dense (periodicPts (Multiplicative (Fin d → ℤ)) X) :=
  PaperLib.Dynamics.Topological.dense_periodicPts_zd_of_isUniformlyExpansive d X hexp

/-- Additive form of Kitchens–Schmidt periodic-point density
(`dense_periodicPts_zd_of_isUniformlyExpansive`). -/
theorem dense_periodicPts_zd_of_isUniformlyExpansive_add
    (d : ℕ) (X : Type*) [AddGroup X] [UniformSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [DistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    Dense (periodicPts (Multiplicative (Fin d → ℤ)) X) := by
  let G := Multiplicative (Fin d → ℤ)
  let _ : MulDistribMulAction G (Multiplicative X) :=
    { smul := fun g x ↦ Multiplicative.ofAdd (g • x.toAdd)
      one_smul := fun x ↦ congrArg Multiplicative.ofAdd (one_smul G x.toAdd)
      mul_smul := fun g h x ↦ congrArg Multiplicative.ofAdd (mul_smul g h x.toAdd)
      smul_mul := fun g x y ↦ congrArg Multiplicative.ofAdd (smul_add g x.toAdd y.toAdd)
      smul_one := fun g ↦ congrArg Multiplicative.ofAdd (smul_zero g) }
  have : ContinuousConstSMul G (Multiplicative X) :=
    ⟨fun g ↦ continuous_ofAdd.comp ((continuous_const_smul g).comp continuous_toAdd)⟩
  have : CompactSpace (Multiplicative X) := inferInstanceAs (CompactSpace X)
  have : TopologicalSpace.MetrizableSpace (Multiplicative X) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace X)
  have hexp' : IsUniformlyExpansive G (Multiplicative X) := by
    obtain ⟨U, hU, hsep⟩ := hexp
    exact ⟨U, hU, fun a b hab ↦ congrArg Multiplicative.ofAdd (hsep a.toAdd b.toAdd hab)⟩
  have hdense := dense_periodicPts_zd_of_isUniformlyExpansive d (Multiplicative X) hexp'
  intro x
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨y, hyV, hyP⟩ := mem_closure_iff_nhds.mp (hdense (Multiplicative.ofAdd x)) V hV
  exact ⟨Multiplicative.toAdd y, hyV, hyP⟩

/-- Surjunctivity of uniformly expansive algebraic $\mathbb{Z}^d$-actions on compact metrizable
groups, combining `dense_periodicPts_zd_of_isUniformlyExpansive` with
`IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts`. -/
theorem isSurjunctive_zd_of_isUniformlyExpansive
    (d : ℕ) (X : Type*) [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) X :=
  IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts hexp
    (dense_periodicPts_zd_of_isUniformlyExpansive d X hexp)

/-- Metric expansivity form of `isSurjunctive_zd_of_isUniformlyExpansive` on compact metric groups.
-/
theorem isSurjunctive_zd_of_isExpansive
    (d : ℕ) (X : Type*) [Group X] [MetricSpace X] [IsTopologicalGroup X]
    [CompactSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : IsExpansive (Multiplicative (Fin d → ℤ)) X) :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) X :=
  isSurjunctive_zd_of_isUniformlyExpansive d X (isExpansive_iff_isUniformlyExpansive.mp hexp)

/-- Additive form of `isSurjunctive_zd_of_isUniformlyExpansive`. -/
theorem isSurjunctive_zd_of_isUniformlyExpansive_add
    (d : ℕ) (X : Type*) [AddGroup X] [UniformSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [DistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) X :=
  IsSurjunctive.of_isUniformlyExpansive_of_dense_periodicPts hexp
    (dense_periodicPts_zd_of_isUniformlyExpansive_add d X hexp)

end KitchensSchmidt

section LindSchmidtWardMahlerEntropy

/-- **Lind–Schmidt–Ward Mahler-measure entropy theorem** (Douglas Lind, Klaus Schmidt, and Tom
Ward, *Mahler measure and entropy for commuting automorphisms of compact groups*, Invent. Math.
**101** (1990), 593–629, Theorem 3.1; Klaus Schmidt, *Dynamical Systems of Algebraic Origin*,
Progress in Mathematics **128**, Birkhäuser, 1995, Theorem 18.1): for every integer $d \ge 1$ and
every nonzero Laurent polynomial $f \in \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, the
$\mathbb{Z}^d$-topological entropy of the principal algebraic subshift $X_f \subset
\mathbb{T}^{\mathbb{Z}^d}$ equals $\log M(f)$. -/
theorem zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure
    {d : ℕ} (hd : 1 ≤ d) {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    zdTopologicalEntropy d (PrincipalSubshift d f) =
      (Real.log (LaurentPolynomialZ.mahlerMeasure f) : EReal) :=
  open PaperLib.Dynamics.TopologicalEntropy in
  le_antisymm
    (zdTopologicalEntropy_principalSubshift_le_log_mahlerMeasure hd hf)
    (log_mahlerMeasure_le_zdTopologicalEntropy_principalSubshift hd hf)

/-- Extension of `zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure` to **all** dimensions
$d \in \mathbb{N}$ (combining the $d \ge 1$ Lind–Schmidt–Ward theorem with the $d = 0$ evaluation
`zdTopologicalEntropy_principalSubshift_zero_dim`). -/
theorem zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure_all
    {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    zdTopologicalEntropy d (PrincipalSubshift d f) =
      (Real.log (LaurentPolynomialZ.mahlerMeasure f) : EReal) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact zdTopologicalEntropy_principalSubshift_zero_dim hf
  · exact zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure hd hf

/-- Absolute-value Mahler-measure entropy formula $h_{\mathrm{top}}(X_f, \mathbb{Z}^d) =
|\log M(f)|$ for every $d \in \mathbb{N}$ and nonzero $f \in R_d$. -/
theorem zdTopologicalEntropy_principalSubshift_eq_abs_log_mahlerMeasure
    {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    zdTopologicalEntropy d (PrincipalSubshift d f) =
      ((|Real.log (LaurentPolynomialZ.mahlerMeasure f)| : ℝ) : EReal) := by
  rw [LaurentPolynomialZ.abs_log_mahlerMeasure_eq_log,
    zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure_all hf]

/-- Every principal algebraic subshift $X_f$ associated to a nonzero $f \in R_d$ has finite
$\mathbb{Z}^d$-topological entropy. -/
theorem hasFiniteTopologicalEntropy_principalSubshift_of_ne_zero
    {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    HasFiniteTopologicalEntropy d (PrincipalSubshift d f) := by
  rw [hasFiniteTopologicalEntropy_iff,
    zdTopologicalEntropy_principalSubshift_eq_log_mahlerMeasure_all hf]
  exact EReal.coe_lt_top _

end LindSchmidtWardMahlerEntropy

end PaperLib.Dynamics
