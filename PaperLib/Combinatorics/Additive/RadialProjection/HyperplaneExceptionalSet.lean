module

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.LinearSet.TraceDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.SetLike.Fintype

/-!
# Hyperplane-Projection Exceptional Set Bounds in Finite-Dimensional Vector Spaces

This module defines the hyperplane-projection coset count `PaperLib.Grassmannian.orthoProjCard` and
the corresponding exceptional set `PaperLib.Grassmannian.hyperplaneExceptionalSet` of
$1$-dimensional subspaces over a finite field $F$, connects `orthoProjCard` to double dot-product
orthogonality $|\pi_{V^\perp}(E)|$, proves the $2$-dimensional base case, the hyperplane sharpness
witness for $d \ge 3$, the necessity of the $q^{d-2}$ floor, Chen's low-threshold bound
$|\mathcal{T}_2| \le 4N$, and the fixed-parameter Bright–Gan hyperplane exceptional-set bound, all
under standard Lean axioms.

## Main declarations

- `PaperLib.Grassmannian.orthoProjCard`: coset cardinality $|\pi_{V^\perp}(E)| = |q_V(E)|$ of a
  finite subset $E \subseteq F^d$ modulo a $1$-dimensional subspace $V \in \mathrm{Gr}_F(1, F^d)$.
- `PaperLib.Grassmannian.orthoProjCard_eq_ortho_ortho`: identification of `orthoProjCard E V` with
  the coset count modulo $(V^\perp)^\perp$ with respect to `LinearMap.dotProductBilinForm F d`.
- `PaperLib.Grassmannian.hyperplaneExceptionalSet`: exceptional set
  $\mathcal{T}_2(G(d, 1), E, N) = \{V \in \mathrm{Gr}_F(1, F^d) : |\pi_{V^\perp}(E)| \le N\}$.
- `PaperLib.Grassmannian.card_hyperplaneExceptionalSet_fin_two_le`: $d = 2$ base case with explicit
  constant $C = 2$.
- `PaperLib.Grassmannian.exists_hyperplane_card_hyperplaneExceptionalSet_gt`: $d \ge 3$ sharpness
  witness on the coordinate hyperplane $\{x \in F^d : x_{d-1} = 0\}$ showing that
  $|\mathcal{T}_2(G(d, 1), H, q^{d-2})| > q^{d-2}$.
- `PaperLib.Grassmannian.not_exists_const_card_hyperplaneExceptionalSet_le_without_floor`:
  refutation showing that the $q^{d-2}$ floor in the `max` cannot be omitted for $d \ge 3$.
- `PaperLib.Grassmannian.card_hyperplaneExceptionalSet_le_four_mul`: Chen's low-threshold
  double-counting bound $|\mathcal{T}_2(G(d, 1), E, N)| \le 4N$ for $0 \le N < |E|/2$.
- `PaperLib.Grassmannian.brightGan_hyperplane_exceptional_set_le`: fixed-parameter $(d, a, N)$
  hyperplane-projection exceptional-set bound matching Bright–Gan's inequality shape with
  explicit constant $C = \max(16, 8N)$.
-/

public section

universe u

namespace PaperLib.Grassmannian

open _root_.Grassmannian

section OrthoProjCard

variable {F : Type u} [Field F] {d : ℕ}

/-- Cardinality $|\pi_{V^\perp}(E)|$ of the quotient image of $E \subseteq F^d$ modulo a
$1$-dimensional subspace $V \in \mathrm{Gr}_F(1, F^d)$, counting the affine line cosets $x + V$
that intersect $E$. -/
noncomputable def orthoProjCard (E : Finset (Fin d → F))
    (V : Grassmannian F 1 (Fin d → F)) : ℕ :=
  let _ := Classical.decEq ((Fin d → F) ⧸ V.submodule)
  (E.image V.submodule.mkQ).card

/-- Definitional unfolding of `PaperLib.Grassmannian.orthoProjCard`. -/
theorem orthoProjCard_def (E : Finset (Fin d → F)) (V : Grassmannian F 1 (Fin d → F)) :
    orthoProjCard E V =
      (@Finset.image _ _ (Classical.decEq ((Fin d → F) ⧸ V.submodule))
        V.submodule.mkQ E).card := by
  rw [orthoProjCard]

/-- Compatibility of `PaperLib.Grassmannian.orthoProjCard` with any `DecidableEq` instance on the
quotient space `(Fin d → F) ⧸ V.submodule`. -/
theorem orthoProjCard_eq_card_image (E : Finset (Fin d → F))
    (V : Grassmannian F 1 (Fin d → F)) [DecidableEq ((Fin d → F) ⧸ V.submodule)] :
    orthoProjCard E V = (E.image V.submodule.mkQ).card := by
  rw [orthoProjCard_def]
  congr! 2

/-- The hyperplane-projection coset count of the empty finset is zero. -/
@[simp, grind =]
theorem orthoProjCard_empty (V : Grassmannian F 1 (Fin d → F)) :
    orthoProjCard (∅ : Finset (Fin d → F)) V = 0 := by
  classical
  rw [orthoProjCard_eq_card_image, Finset.image_empty, Finset.card_empty]

/-- The hyperplane-projection coset count of $E$ is at most $|E|$. -/
theorem orthoProjCard_le_card (E : Finset (Fin d → F)) (V : Grassmannian F 1 (Fin d → F)) :
    orthoProjCard E V ≤ E.card := by
  classical
  rw [orthoProjCard_eq_card_image]
  exact Finset.card_image_le

private lemma card_image_mkQ_congr {W₁ W₂ : Submodule F (Fin d → F)} (h : W₁ = W₂)
    [DecidableEq ((Fin d → F) ⧸ W₁)] [DecidableEq ((Fin d → F) ⧸ W₂)]
    (E : Finset (Fin d → F)) :
    (E.image W₁.mkQ).card = (E.image W₂.mkQ).card := by
  subst h
  congr! 2

/-- Double dot-product orthogonality identification: for any $V \in \mathrm{Gr}_F(1, F^d)$,
`orthoProjCard E V` equals the number of cosets of $(V^\perp)^\perp$ intersecting $E$ with
respect to `LinearMap.dotProductBilinForm F d`. -/
theorem orthoProjCard_eq_ortho_ortho (E : Finset (Fin d → F))
    (V : Grassmannian F 1 (Fin d → F))
    [DecidableEq ((Fin d → F) ⧸
      LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d)
        (LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d) V.submodule))] :
    (E.image (LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d)
      (LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d)
        V.submodule)).mkQ).card =
      orthoProjCard E V := by
  classical
  have hdouble :
      LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d)
        (LinearMap.BilinForm.orthogonal (LinearMap.dotProductBilinForm F d) V.submodule) =
        V.submodule :=
    LinearMap.BilinForm.orthogonal_orthogonal
      (LinearMap.nondegenerate_dotProductBilinForm F d)
      (LinearMap.isRefl_dotProductBilinForm F d) V.submodule
  rw [orthoProjCard_eq_card_image]
  exact card_image_mkQ_congr hdouble E

end OrthoProjCard

section ExceptionalSet

variable {F : Type u} [Field F] [Fintype F] {d : ℕ}

/-- The hyperplane-projection exceptional set
$\mathcal{T}_2(G(d, 1), E, N) = \{V \in \mathrm{Gr}_F(1, F^d) : |\pi_{V^\perp}(E)| \le N\}$
consisting of $1$-dimensional subspaces $V$ whose quotient projection of $E$ has size at most
$N$. -/
noncomputable def hyperplaneExceptionalSet (E : Finset (Fin d → F)) (N : ℝ) :
    Finset (Grassmannian F 1 (Fin d → F)) :=
  let _ := Classical.decPred
    (fun V : Grassmannian F 1 (Fin d → F) ↦ (orthoProjCard E V : ℝ) ≤ N)
  Finset.univ.filter (fun V ↦ (orthoProjCard E V : ℝ) ≤ N)

/-- Definitional unfolding of `PaperLib.Grassmannian.hyperplaneExceptionalSet`. -/
theorem hyperplaneExceptionalSet_def (E : Finset (Fin d → F)) (N : ℝ) :
    hyperplaneExceptionalSet E N =
      @Finset.filter (Grassmannian F 1 (Fin d → F))
        (fun V ↦ (orthoProjCard E V : ℝ) ≤ N) (Classical.decPred _) Finset.univ := by
  rw [hyperplaneExceptionalSet]

/-- Membership characterization for `PaperLib.Grassmannian.hyperplaneExceptionalSet`. -/
@[simp, grind =]
theorem mem_hyperplaneExceptionalSet_iff {E : Finset (Fin d → F)} {N : ℝ}
    {V : Grassmannian F 1 (Fin d → F)} :
    V ∈ hyperplaneExceptionalSet E N ↔ (orthoProjCard E V : ℝ) ≤ N := by
  rw [hyperplaneExceptionalSet_def]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ V))

end ExceptionalSet

section StandardAxiomTheorems

private lemma inf_eq_bot_of_ne_finrank_one {F : Type u} [Field F] {d : ℕ}
    {V₁ V₂ : Grassmannian F 1 (Fin d → F)} (hne : V₁ ≠ V₂) :
    V₁.submodule ⊓ V₂.submodule = ⊥ := by
  by_contra hbot
  have hne0 : Module.finrank F ↥(V₁.submodule ⊓ V₂.submodule) ≠ 0 := by
    rwa [ne_eq, Submodule.finrank_eq_zero]
  have hle₁ : Module.finrank F ↥(V₁.submodule ⊓ V₂.submodule) ≤ Module.finrank F V₁.submodule :=
    Submodule.finrank_mono inf_le_left
  have hdim₁ : Module.finrank F V₁.submodule = 1 := V₁.finrank_submodule
  have heq₁ : V₁.submodule ⊓ V₂.submodule = V₁.submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have hsub : V₁.submodule ≤ V₂.submodule := heq₁ ▸ inf_le_right
  have heq : V₁.submodule = V₂.submodule :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [V₁.finrank_submodule, V₂.finrank_submodule])
  exact hne (_root_.Grassmannian.ext heq)

/-- **Two-Dimensional Base Case (under standard Lean axioms)**: in $F^2$, for any
$E \subseteq F^2$ of size $|E| = q^a$ and any $1 < N < q^{a/2}$, at most one line $V \in
\mathrm{Gr}_F(1, F^2)$ can satisfy $|\pi_{V^\perp}(E)| \le N$, yielding the Bright–Gan upper
bound with explicit constant $C = 2$. -/
theorem card_hyperplaneExceptionalSet_fin_two_le
    {F : Type u} [Field F] [Fintype F] (E : Finset (Fin 2 → F)) {a N : ℝ}
    (hN : 1 < N) (hE : (E.card : ℝ) = (Fintype.card F : ℝ) ^ a)
    (hN_ub : N < (Fintype.card F : ℝ) ^ (a / 2)) :
    ((hyperplaneExceptionalSet E N).card : ℝ) ≤
      2 * Real.log (Fintype.card F) *
        max ((Fintype.card F : ℝ) ^ (2 - 1 : ℕ) * N ^ 2 / (E.card : ℝ) ^ 2)
          ((Fintype.card F : ℝ) ^ (2 - 2 : ℕ)) := by
  classical
  have hcard_le_one : (hyperplaneExceptionalSet E N).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun V₁ hV₁ V₂ hV₂ ↦ ?_
    by_contra hne
    have hinf : V₁.submodule ⊓ V₂.submodule = ⊥ := inf_eq_bot_of_ne_finrank_one hne
    let φ : (Fin 2 → F) → ((Fin 2 → F) ⧸ V₁.submodule) × ((Fin 2 → F) ⧸ V₂.submodule) :=
      fun x ↦ (V₁.submodule.mkQ x, V₂.submodule.mkQ x)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have h1 : x - y ∈ V₁.submodule := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
        exact congrArg Prod.fst hxy
      have h2 : x - y ∈ V₂.submodule := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
        exact congrArg Prod.snd hxy
      have hmem : x - y ∈ (⊥ : Submodule F (Fin 2 → F)) := hinf ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
      exact sub_eq_zero.mp ((Submodule.mem_bot F).mp hmem)
    have hsub : E.image φ ⊆ (E.image V₁.submodule.mkQ) ×ˢ (E.image V₂.submodule.mkQ) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    have hprod_nat : E.card ≤ orthoProjCard E V₁ * orthoProjCard E V₂ := by
      calc E.card = (E.image φ).card := (Finset.card_image_of_injective E hφ_inj).symm
        _ ≤ ((E.image V₁.submodule.mkQ) ×ˢ (E.image V₂.submodule.mkQ)).card :=
          Finset.card_le_card hsub
        _ = (E.image V₁.submodule.mkQ).card * (E.image V₂.submodule.mkQ).card :=
          Finset.card_product _ _
        _ = orthoProjCard E V₁ * orthoProjCard E V₂ := by
          rw [orthoProjCard_eq_card_image, orthoProjCard_eq_card_image]
    have h1 : (orthoProjCard E V₁ : ℝ) ≤ N := mem_hyperplaneExceptionalSet_iff.mp hV₁
    have h2 : (orthoProjCard E V₂ : ℝ) ≤ N := mem_hyperplaneExceptionalSet_iff.mp hV₂
    have hN_nonneg : 0 ≤ N := (zero_lt_one.trans hN).le
    have hE_le_sq : (E.card : ℝ) ≤ N ^ 2 := by
      have hprod_real : (E.card : ℝ) ≤ (orthoProjCard E V₁ : ℝ) * (orthoProjCard E V₂ : ℝ) := by
        exact_mod_cast hprod_nat
      calc (E.card : ℝ) ≤ (orthoProjCard E V₁ : ℝ) * (orthoProjCard E V₂ : ℝ) := hprod_real
        _ ≤ N * N := mul_le_mul h1 h2 (Nat.cast_nonneg _) hN_nonneg
        _ = N ^ 2 := (sq N).symm
    have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    have hsq_lt : N ^ 2 < (E.card : ℝ) := by
      have hpow_lt : N ^ (2 : ℕ) < ((Fintype.card F : ℝ) ^ (a / 2)) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hN_ub hN_nonneg two_ne_zero
      rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ (a / 2)) 2,
        ← Real.rpow_mul hq_nonneg, show a / 2 * (2 : ℕ) = a by norm_num, ← hE] at hpow_lt
      exact hpow_lt
    linarith
  have hq_ge_two : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hlog_gt : (1 : ℝ) < 2 * Real.log (Fintype.card F) := by
    have hlog_le : Real.log 2 ≤ Real.log (Fintype.card F) :=
      Real.log_le_log (by norm_num) hq_ge_two
    linarith [Real.log_two_gt_d9]
  have hmax_ge : (1 : ℝ) ≤
      max ((Fintype.card F : ℝ) ^ (2 - 1 : ℕ) * N ^ 2 / (E.card : ℝ) ^ 2)
        ((Fintype.card F : ℝ) ^ (2 - 2 : ℕ)) := by
    have hpow0 : (Fintype.card F : ℝ) ^ (2 - 2 : ℕ) = 1 := by simp
    exact hpow0 ▸ le_max_right _ _
  have hrhs_ge : (1 : ℝ) ≤
      2 * Real.log (Fintype.card F) *
        max ((Fintype.card F : ℝ) ^ (2 - 1 : ℕ) * N ^ 2 / (E.card : ℝ) ^ 2)
          ((Fintype.card F : ℝ) ^ (2 - 2 : ℕ)) := by
    nlinarith
  have hcard_real : ((hyperplaneExceptionalSet E N).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard_le_one
  exact hcard_real.trans hrhs_ge

private noncomputable def coordHyperplane {F : Type u} [Field F]
    (d : ℕ) (hd : 1 ≤ d) : Submodule F (Fin d → F) :=
  LinearMap.ker (LinearMap.proj ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)

private noncomputable def coordHyperplaneFinset {F : Type u} [Field F] [Fintype F]
    (d : ℕ) (hd : 1 ≤ d) : Finset (Fin d → F) :=
  let _ := Classical.decEq F
  Finset.univ.filter (fun x : Fin d → F ↦ x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0)

private lemma mem_coordHyperplaneFinset_iff {F : Type u} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) {x : Fin d → F} :
    x ∈ coordHyperplaneFinset (F := F) d hd ↔ x ∈ coordHyperplane (F := F) d hd := by
  classical
  change x ∈ (@Finset.filter _
    (fun x : Fin d → F ↦ x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0)
    (Classical.decPred _) Finset.univ) ↔
      x ∈ LinearMap.ker (LinearMap.proj ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
  rw [Finset.mem_filter, LinearMap.mem_ker, LinearMap.proj_apply]
  exact and_iff_right (Finset.mem_univ x)

private lemma finrank_coordHyperplane {F : Type u} [Field F]
    {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank F (coordHyperplane (F := F) d hd) = d - 1 := by
  let i₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i₀ : (Fin d → F) →ₗ[F] F)
  have hsurj : Function.Surjective (LinearMap.proj i₀ : (Fin d → F) →ₗ[F] F) :=
    Function.surjective_eval i₀
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  change 1 + Module.finrank F (coordHyperplane (F := F) d hd) = d at hrn
  omega

private lemma card_coordHyperplaneFinset {F : Type u} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) :
    (coordHyperplaneFinset (F := F) d hd).card = Fintype.card F ^ (d - 1) := by
  classical
  let Hsub := coordHyperplane (F := F) d hd
  have : Finite Hsub := Module.finite_of_finite F
  let _ : Fintype Hsub := Fintype.ofFinite Hsub
  have hcard_sub : Nat.card Hsub = Fintype.card F ^ (d - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_coordHyperplane hd,
      Nat.card_eq_fintype_card]
  have hbij : (coordHyperplaneFinset (F := F) d hd).card = Fintype.card Hsub := by
    refine Finset.card_bij
      (fun x hx ↦ ⟨x, (mem_coordHyperplaneFinset_iff hd).mp hx⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, (mem_coordHyperplaneFinset_iff hd).mpr y.2, rfl⟩)
  rw [hbij, ← Nat.card_eq_fintype_card, hcard_sub]

private lemma orthoProjCard_coordHyperplaneFinset_of_le {F : Type u} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) (V : Grassmannian F 1 (Fin d → F))
    (hV : V.submodule ≤ coordHyperplane (F := F) d (by omega)) :
    orthoProjCard (coordHyperplaneFinset (F := F) d (by omega)) V = Fintype.card F ^ (d - 2) := by
  classical
  let Hsub := coordHyperplane (F := F) d (by omega)
  let H := coordHyperplaneFinset (F := F) d (by omega)
  let f : Hsub →ₗ[F] ((Fin d → F) ⧸ V.submodule) := V.submodule.mkQ.domRestrict Hsub
  have hker : LinearMap.ker f = V.submodule.comap Hsub.subtype := by
    ext ⟨x, hx⟩
    simp [f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hker_dim : Module.finrank F (LinearMap.ker f) = 1 := by
    rw [hker, (Submodule.comapSubtypeEquivOfLe hV).finrank_eq, V.finrank_submodule]
  have hdim_range : Module.finrank F (LinearMap.range f) = d - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hker_dim, finrank_coordHyperplane (by omega)] at hrn
    omega
  have hcard_range : Nat.card (LinearMap.range f) = Fintype.card F ^ (d - 2) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hdim_range, Nat.card_eq_fintype_card]
  have hbij : (H.image V.submodule.mkQ).card = Fintype.card (LinearMap.range f) := by
    refine Finset.card_bij
      (fun q hq ↦ ⟨q, by
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        exact ⟨⟨x, (mem_coordHyperplaneFinset_iff (by omega)).mp hx⟩, rfl⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨q, x, hx⟩ _ ↦ ⟨q, Finset.mem_image.mpr
        ⟨x.1, (mem_coordHyperplaneFinset_iff (by omega)).mpr x.2, hx⟩, rfl⟩)
  rw [orthoProjCard_eq_card_image]
  change (H.image V.submodule.mkQ).card = Fintype.card F ^ (d - 2)
  rw [hbij, ← Nat.card_eq_fintype_card, hcard_range]

private lemma coordHyperplaneFinset_exceptional_card_ge {F : Type u} [Field F] [Fintype F]
    {d : ℕ} (hd : 3 ≤ d) :
    qBinom (Fintype.card F) (d - 1) 1 ≤
      (hyperplaneExceptionalSet (coordHyperplaneFinset (F := F) d (by omega))
        ((Fintype.card F : ℝ) ^ (d - 2 : ℕ))).card := by
  classical
  let Hsub := coordHyperplane (F := F) d (by omega)
  let H := coordHyperplaneFinset (F := F) d (by omega)
  let W := Finset.univ.filter (fun w : Submodule F (Fin d → F) ↦ w ≤ Hsub ∧ Module.finrank F w = 1)
  have hW_card : W.card = qBinom (Fintype.card F) (d - 1) 1 := by
    rw [Submodule.card_le_and_finrank_eq Hsub 1, finrank_coordHyperplane (by omega)]
  let g : W → Grassmannian F 1 (Fin d → F) :=
    fun w ↦ ⟨w.1, inferInstance, (Finset.mem_filter.mp w.2).2.2⟩
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ h
    exact Subtype.ext (congrArg _root_.Grassmannian.submodule h)
  have hsub :
      W.attach.image g ⊆ hyperplaneExceptionalSet H ((Fintype.card F : ℝ) ^ (d - 2 : ℕ)) := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨w, _, rfl⟩
    rw [mem_hyperplaneExceptionalSet_iff]
    have hproj := orthoProjCard_coordHyperplaneFinset_of_le (by omega) (g w)
      (Finset.mem_filter.mp w.2).2.1
    change (orthoProjCard H (g w) : ℝ) ≤ (Fintype.card F : ℝ) ^ (d - 2 : ℕ)
    rw [hproj]
    exact_mod_cast le_rfl
  calc qBinom (Fintype.card F) (d - 1) 1
      = W.card := hW_card.symm
    _ = W.attach.card := (Finset.card_attach).symm
    _ = (W.attach.image g).card := (Finset.card_image_of_injective W.attach hg_inj).symm
    _ ≤ (hyperplaneExceptionalSet H ((Fintype.card F : ℝ) ^ (d - 2 : ℕ))).card :=
      Finset.card_le_card hsub

/-- **Hyperplane Sharpness Witness (under standard Lean axioms)**: for every finite field $F$ of
cardinality $q = |F|$ and every dimension $d \ge 3$, the coordinate hyperplane
$H = \{x \in F^d : x_{d-1} = 0\}$ satisfies $|H| = q^{d-1}$ ($a = d - 1$) and, at threshold
$N = q^{d-2}$ (so $1 < N < q^{(a + d - 2)/2}$), every $1$-dimensional subspace $V \le H$ lies
in $\mathcal{T}_2(G(d, 1), H, q^{d-2})$, giving
$|\mathcal{T}_2(G(d, 1), H, q^{d-2})| \ge \binom{d-1}{1}_q > q^{d-2}$. Thus the $q^{d-2}$ floor in
the Bright–Gan bound is sharp and cannot be omitted. -/
theorem exists_hyperplane_card_hyperplaneExceptionalSet_gt
    {F : Type u} [Field F] [Fintype F] {d : ℕ} (hd : 3 ≤ d) :
    ∃ E : Finset (Fin d → F),
      (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) ∧
      1 < (Fintype.card F : ℝ) ^ (d - 2 : ℕ) ∧
      (Fintype.card F : ℝ) ^ (d - 2 : ℕ) <
        (Fintype.card F : ℝ) ^ ((((d - 1 : ℕ) : ℝ) + (d : ℝ) - 2) / 2) ∧
      (Fintype.card F : ℝ) ^ (d - 2 : ℕ) <
        ((hyperplaneExceptionalSet E ((Fintype.card F : ℝ) ^ (d - 2 : ℕ))).card : ℝ) := by
  let H := coordHyperplaneFinset (F := F) d (by omega)
  have hH_card : (H.card : ℝ) = (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
    rw [card_coordHyperplaneFinset (F := F) (by omega), Nat.cast_pow, Real.rpow_natCast]
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hN_gt_one : 1 < (Fintype.card F : ℝ) ^ (d - 2 : ℕ) :=
    one_lt_pow₀ hq_gt_one (by omega)
  have hN_ub : (Fintype.card F : ℝ) ^ (d - 2 : ℕ) <
      (Fintype.card F : ℝ) ^ ((((d - 1 : ℕ) : ℝ) + (d : ℝ) - 2) / 2) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) (d - 2)]
    refine Real.rpow_lt_rpow_of_exponent_lt hq_gt_one ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hqb_gt : Fintype.card F ^ (d - 2) < qBinom (Fintype.card F) (d - 1) 1 := by
    rw [qBinom_one_right, show d - 1 = (d - 2) + 1 by omega, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (d - 2), Fintype.card F ^ i := by
      refine Finset.sum_pos (fun i _ ↦ pow_pos Fintype.card_pos i) ?_
      exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hT_gt : (Fintype.card F : ℝ) ^ (d - 2 : ℕ) <
      ((hyperplaneExceptionalSet H ((Fintype.card F : ℝ) ^ (d - 2 : ℕ))).card : ℝ) := by
    have hnat : Fintype.card F ^ (d - 2) <
        (hyperplaneExceptionalSet H ((Fintype.card F : ℝ) ^ (d - 2 : ℕ))).card :=
      hqb_gt.trans_le (coordHyperplaneFinset_exceptional_card_ge hd)
    exact_mod_cast hnat
  exact ⟨H, hH_card, hN_gt_one, hN_ub, hT_gt⟩

/-- **Floor-Sharpness Refutation (under standard Lean axioms)**: for every $d \ge 3$, no
universal constant $C > 0$ can satisfy the Bright–Gan exceptional-set bound without the
$q^{d-2}$ floor inside $\max$. -/
theorem not_exists_const_card_hyperplaneExceptionalSet_le_without_floor
    {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F] (E : Finset (Fin d → F)) (a N : ℝ),
        1 < N →
        (E.card : ℝ) = (Fintype.card F : ℝ) ^ a →
        N < (Fintype.card F : ℝ) ^ ((a + (d : ℝ) - 2) / 2) →
        ((hyperplaneExceptionalSet E N).card : ℝ) ≤
          C * Real.log (Fintype.card F) *
            ((Fintype.card F : ℝ) ^ (d - 1 : ℕ) * N ^ 2 / (E.card : ℝ) ^ 2) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * C ^ 2)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes M
  have : Fact p.Prime := ⟨hp_prime⟩
  let F := ULift.{u} (ZMod p)
  have hcardF : Fintype.card F = p := by
    rw [Fintype.card_ulift, ZMod.card]
  obtain ⟨E, hE, hN_gt, hN_ub, hT_gt⟩ :=
    exists_hyperplane_card_hyperplaneExceptionalSet_gt (F := F) hd
  have hle := hbound E ((d - 1 : ℕ) : ℝ) ((Fintype.card F : ℝ) ^ (d - 2 : ℕ)) hN_gt hE hN_ub
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs_eq :
      (Fintype.card F : ℝ) ^ (d - 1 : ℕ) * ((Fintype.card F : ℝ) ^ (d - 2 : ℕ)) ^ 2 /
          (E.card : ℝ) ^ 2 =
        (Fintype.card F : ℝ) ^ (d - 3 : ℕ) := by
    rw [hE, Real.rpow_natCast]
    have hpow1 : (Fintype.card F : ℝ) ^ (d - 1 : ℕ) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hexp : 2 * (d - 2) = (d - 3) + (d - 1) := by omega
    rw [← pow_mul, mul_comm (d - 2) 2, hexp, pow_add, ← mul_assoc, pow_two]
    field_simp [hpow1]
  rw [hrhs_eq] at hle
  have hpow_gt : (Fintype.card F : ℝ) ^ (d - 2 : ℕ) <
      C * Real.log (Fintype.card F) * (Fintype.card F : ℝ) ^ (d - 3 : ℕ) :=
    hT_gt.trans_le hle
  have hpow_split : (Fintype.card F : ℝ) ^ (d - 2 : ℕ) =
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (d - 3 : ℕ) := by
    rw [show d - 2 = (d - 3) + 1 by omega, pow_succ']
  rw [hpow_split] at hpow_gt
  have hpow3_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (d - 3 : ℕ) := pow_pos hq_pos _
  have hq_lt : (Fintype.card F : ℝ) < C * Real.log (Fintype.card F) :=
    lt_of_mul_lt_mul_right hpow_gt hpow3_pos.le
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hlog_lt : Real.log (Fintype.card F) < 2 * Real.sqrt (Fintype.card F : ℝ) := by
    have hlog_sqrt : Real.log (Real.sqrt (Fintype.card F : ℝ)) ≤
        Real.sqrt (Fintype.card F : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hsq : (Fintype.card F : ℝ) = Real.sqrt (Fintype.card F : ℝ) ^ 2 :=
      (Real.sq_sqrt hq_pos.le).symm
    have h2log : Real.log (Fintype.card F : ℝ) =
        2 * Real.log (Real.sqrt (Fintype.card F : ℝ)) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hsqrt_lt : Real.sqrt (Fintype.card F : ℝ) < 2 * C := by
    have hmul : (Fintype.card F : ℝ) < 2 * C * Real.sqrt (Fintype.card F : ℝ) := by
      calc (Fintype.card F : ℝ) < C * Real.log (Fintype.card F) := hq_lt
        _ < C * (2 * Real.sqrt (Fintype.card F : ℝ)) := mul_lt_mul_of_pos_left hlog_lt hC_pos
        _ = 2 * C * Real.sqrt (Fintype.card F : ℝ) := by ring
    conv_lhs at hmul => rw [← Real.mul_self_sqrt hq_pos.le]
    exact lt_of_mul_lt_mul_right hmul hsqrt_pos.le
  have hq_lt_4C2 : (Fintype.card F : ℝ) < 4 * C ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsqrt_lt hsqrt_pos.le two_ne_zero
    rw [Real.sq_sqrt hq_pos.le] at hsq
    linarith
  have hM_le_q : (M : ℝ) ≤ (Fintype.card F : ℝ) := by
    rw [hcardF]
    exact_mod_cast hp_ge
  linarith

private lemma qBinom_one_right_le_two_mul_pow {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    qBinom q d 1 ≤ 2 * q ^ (d - 1) := by
  have hsub : 0 < q - 1 := by omega
  have hmul := qBinom_one_right_mul_sub_one q d
  have hpow : q ^ d = q * q ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hle : qBinom q d 1 * (q - 1) ≤ (2 * q ^ (d - 1)) * (q - 1) := by
    calc qBinom q d 1 * (q - 1)
        = q ^ d - 1 := hmul
      _ ≤ q ^ d := Nat.sub_le _ _
      _ = q * q ^ (d - 1) := hpow
      _ ≤ (2 * (q - 1)) * q ^ (d - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * q ^ (d - 1)) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hle hsub

private lemma card_grassmannian_one_le_two_mul_pow {F : Type u} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Grassmannian F 1 (Fin d → F)) ≤ 2 * Fintype.card F ^ (d - 1) := by
  classical
  let W := Finset.univ.filter
    (fun w : Submodule F (Fin d → F) ↦ w ≤ (⊤ : Submodule F (Fin d → F)) ∧ Module.finrank F w = 1)
  have himg_sub : (Finset.univ : Finset (Grassmannian F 1 (Fin d → F))).image
      _root_.Grassmannian.submodule ⊆ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨V, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_top, V.finrank_submodule⟩
  have hW_card : W.card = qBinom (Fintype.card F) d 1 := by
    rw [Submodule.card_le_and_finrank_eq (⊤ : Submodule F (Fin d → F)) 1, finrank_top,
      Module.finrank_fin_fun]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  calc Fintype.card (Grassmannian F 1 (Fin d → F))
      = (Finset.univ : Finset (Grassmannian F 1 (Fin d → F))).card := rfl
    _ = ((Finset.univ : Finset (Grassmannian F 1 (Fin d → F))).image
          _root_.Grassmannian.submodule).card :=
        (Finset.card_image_of_injective _ _root_.Grassmannian.submodule_injective).symm
    _ ≤ W.card := Finset.card_le_card himg_sub
    _ = qBinom (Fintype.card F) d 1 := hW_card
    _ ≤ 2 * Fintype.card F ^ (d - 1) := qBinom_one_right_le_two_mul_pow hq2 hd

private lemma sum_fiber_sq_eq_card_add_offDiag {F : Type u} [Field F] {d : ℕ}
    (W : Submodule F (Fin d → F)) (E : Finset (Fin d → F))
    [DecidableEq ((Fin d → F) ⧸ W)] :
    ∑ c ∈ E.image W.mkQ, (E.filter fun x ↦ W.mkQ x = c).card ^ 2 =
      E.card +
        (@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ W) (Classical.decPred _) (E ×ˢ E)).card := by
  classical
  let P := (E ×ˢ E).filter (fun p ↦ W.mkQ p.1 = W.mkQ p.2)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Fin d → F) × (Fin d → F) ↦ W.mkQ p.1)
    (s := P) (t := E.image W.mkQ) fun p hp ↦ by
      have hpE := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_image_of_mem _ hpE.1
  have hterm : ∀ c ∈ E.image W.mkQ,
      (E.filter fun x ↦ W.mkQ x = c).card ^ 2 = (P.filter fun p ↦ W.mkQ p.1 = c).card := by
    intro c _
    have heq : P.filter (fun p ↦ W.mkQ p.1 = c) =
        (E.filter fun x ↦ W.mkQ x = c) ×ˢ (E.filter fun y ↦ W.mkQ y = c) := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hmk⟩, h1⟩
        exact ⟨⟨hx, h1⟩, ⟨hy, hmk.symm.trans h1⟩⟩
      · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩
        exact ⟨⟨⟨hx, hy⟩, h1.trans h2.symm⟩, h1⟩
    rw [heq, Finset.card_product, sq]
  have hP_sum : ∑ c ∈ E.image W.mkQ, (E.filter fun x ↦ W.mkQ x = c).card ^ 2 = P.card := by
    rw [Finset.sum_congr rfl hterm, ← hfib]
  have hsplit : P.card =
      (P.filter fun p ↦ p.1 = p.2).card + (P.filter fun p ↦ p.1 ≠ p.2).card :=
    (Finset.card_filter_add_card_filter_not (s := P)
      (fun p : (Fin d → F) × (Fin d → F) ↦ p.1 = p.2)).symm
  have hdiag : P.filter (fun p ↦ p.1 = p.2) = E.image (fun x ↦ (x, x)) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, h12⟩
      exact ⟨p.1, hx, Prod.ext rfl h12⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, rfl⟩, rfl⟩
  have hdiag_card : (P.filter fun p ↦ p.1 = p.2).card = E.card := by
    rw [hdiag, Finset.card_image_of_injective E fun x y h ↦ congrArg Prod.fst h]
  have hoff : P.filter (fun p ↦ p.1 ≠ p.2) =
      @Finset.filter ((Fin d → F) × (Fin d → F))
        (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ W) (Classical.decPred _) (E ×ˢ E) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product]
    have hsub : W.mkQ p.1 = W.mkQ p.2 ↔ p.1 - p.2 ∈ W := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    tauto
  rw [hP_sum, hsplit, hdiag_card, hoff]

/-- **Chen's Low-Threshold Hyperplane-Projection Bound**: for any finite field $F$, dimension $d$,
subset $E \subseteq F^d$, and $0 \le N < |E|/2$,
$|\mathcal{T}_2(\mathrm{Gr}_F(1, F^d), E, N)| \le 4 N$. -/
theorem card_hyperplaneExceptionalSet_le_four_mul
    {F : Type u} [Field F] [Fintype F] {d : ℕ} (E : Finset (Fin d → F))
    {N : ℝ} (hN0 : 0 ≤ N) (hNE : N < (E.card : ℝ) / 2) :
    ((hyperplaneExceptionalSet E N).card : ℝ) ≤ 4 * N := by
  classical
  let T := hyperplaneExceptionalSet E N
  have hEpos : 0 < (E.card : ℝ) := by linarith
  have hper : ∀ V ∈ T, (E.card : ℝ) ^ 2 ≤
      N * ((E.card : ℝ) +
        ((@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
          (E ×ˢ E)).card : ℝ)) := by
    intro V hV
    have hcs := sq_sum_le_card_mul_sum_sq (s := E.image V.submodule.mkQ)
      (f := fun c ↦ ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ))
    have hsumE : ∑ c ∈ E.image V.submodule.mkQ,
        ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (f := V.submodule.mkQ) (s := E) (t := E.image V.submodule.mkQ)
        fun x hx ↦ Finset.mem_image_of_mem _ hx).symm
    have hsq : ∑ c ∈ E.image V.submodule.mkQ,
        ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ) ^ 2 =
        (E.card : ℝ) +
          ((@Finset.filter ((Fin d → F) × (Fin d → F))
            (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
            (E ×ˢ E)).card : ℝ) := by
      exact_mod_cast sum_fiber_sq_eq_card_add_offDiag V.submodule E
    have hbound : ((E.image V.submodule.mkQ).card : ℝ) ≤ N := by
      rw [← orthoProjCard_eq_card_image]
      exact mem_hyperplaneExceptionalSet_iff.mp hV
    have hsq_nn : 0 ≤ ∑ c ∈ E.image V.submodule.mkQ,
        ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hsumE] at hcs
    calc (E.card : ℝ) ^ 2
        ≤ ((E.image V.submodule.mkQ).card : ℝ) *
            ∑ c ∈ E.image V.submodule.mkQ,
              ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ) ^ 2 := hcs
      _ ≤ N * ∑ c ∈ E.image V.submodule.mkQ,
              ((E.filter fun x ↦ V.submodule.mkQ x = c).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hbound hsq_nn
      _ = _ := by rw [hsq]
  have hsumT : (T.card : ℝ) * (E.card : ℝ) ^ 2 ≤
      N * ((T.card : ℝ) * (E.card : ℝ) +
        ∑ V ∈ T, ((@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
          (E ×ˢ E)).card : ℝ)) := by
    have h1 : (T.card : ℝ) * (E.card : ℝ) ^ 2 ≤
        ∑ V ∈ T, N * ((E.card : ℝ) +
          ((@Finset.filter ((Fin d → F) × (Fin d → F))
            (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
            (E ×ˢ E)).card : ℝ)) := by
      calc (T.card : ℝ) * (E.card : ℝ) ^ 2 = ∑ _V ∈ T, (E.card : ℝ) ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum hper
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  let offDiag := (E ×ˢ E).filter (fun p : (Fin d → F) × (Fin d → F) ↦ p.1 ≠ p.2)
  have hswap :
      (∑ V ∈ T, (@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) (E ×ˢ E)).card) =
        ∑ p ∈ offDiag,
          (@Finset.filter (Grassmannian F 1 (Fin d → F))
            (fun V ↦ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) T).card := by
    have hcongr : ∀ V ∈ T,
        (@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) (E ×ˢ E)).card =
        ∑ p ∈ offDiag, if p.1 - p.2 ∈ V.submodule then 1 else 0 := fun V _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext p
      simp only [offDiag, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hoff_sum :
      (∑ V ∈ T, ((@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
          (E ×ˢ E)).card : ℝ)) ≤ (E.card : ℝ) ^ 2 := by
    have hnat : (∑ V ∈ T, ((@Finset.filter ((Fin d → F) × (Fin d → F))
          (fun p ↦ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ V.submodule) (Classical.decPred _)
          (E ×ˢ E)).card : ℝ)) =
        ∑ p ∈ offDiag,
          ((@Finset.filter (Grassmannian F 1 (Fin d → F))
            (fun V ↦ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) T).card : ℝ) := by
      exact_mod_cast hswap
    rw [hnat]
    have hle1 : ∑ p ∈ offDiag,
          ((@Finset.filter (Grassmannian F 1 (Fin d → F))
            (fun V ↦ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) T).card : ℝ) ≤
        ∑ _p ∈ offDiag, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
      have hcard1 : (@Finset.filter (Grassmannian F 1 (Fin d → F))
          (fun V ↦ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) T).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun V₁ hV₁ V₂ hV₂ ↦ ?_
        by_contra hVne
        have hinf := inf_eq_bot_of_ne_finrank_one hVne
        have hm1 : p.1 - p.2 ∈ V₁.submodule := (Finset.mem_filter.mp hV₁).2
        have hm2 : p.1 - p.2 ∈ V₂.submodule := (Finset.mem_filter.mp hV₂).2
        have hmem : p.1 - p.2 ∈ (⊥ : Submodule F (Fin d → F)) :=
          hinf ▸ Submodule.mem_inf.mpr ⟨hm1, hm2⟩
        exact hne ((Submodule.mem_bot F).mp hmem)
      exact_mod_cast hcard1
    have hoff_card : (offDiag.card : ℝ) ≤ (E.card : ℝ) ^ 2 := by
      have hsub : offDiag.card ≤ (E ×ˢ E).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← sq] at hsub
      exact_mod_cast hsub
    calc ∑ p ∈ offDiag,
          ((@Finset.filter (Grassmannian F 1 (Fin d → F))
            (fun V ↦ p.1 - p.2 ∈ V.submodule) (Classical.decPred _) T).card : ℝ)
        ≤ ∑ _p ∈ offDiag, (1 : ℝ) := hle1
      _ = (offDiag.card : ℝ) := by simp
      _ ≤ (E.card : ℝ) ^ 2 := hoff_card
  have hmain : (T.card : ℝ) * (E.card : ℝ) ^ 2 ≤
      N * ((T.card : ℝ) * (E.card : ℝ) + (E.card : ℝ) ^ 2) :=
    hsumT.trans (mul_le_mul_of_nonneg_left (add_le_add_right hoff_sum _) hN0)
  have hhalf : (T.card : ℝ) * (E.card : ℝ) * ((E.card : ℝ) / 2) ≤
      (T.card : ℝ) * (E.card : ℝ) * ((E.card : ℝ) - N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmul_le : (T.card : ℝ) * (E.card : ℝ) * ((E.card : ℝ) / 2) ≤ N * (E.card : ℝ) ^ 2 := by
    nlinarith
  have hfinal : (T.card : ℝ) * (E.card : ℝ) ^ 2 ≤ (4 * N) * (E.card : ℝ) ^ 2 := by
    nlinarith [hmul_le]
  exact le_of_mul_le_mul_right hfinal (sq_pos_of_pos hEpos)

/-- **Fixed-Parameter Bright–Gan Hyperplane-Projection Exceptional Set Bound**: in dimension
$d \ge 2$, for any real parameters $a, N \in \mathbb{R}$ with $1 < N$, there exists a constant
$C > 0$ (explicitly $C = \max(16, 8 N)$) such that for every finite field $F$ of cardinality
$q = |F|$ and every subset $E \subseteq F^d$ with $|E| = q^a$ and $N < q^{(a + d - 2)/2}$,
$|\{V \in \mathrm{Gr}_F(1, F^d) : |\pi_{V^\perp}(E)| \le N\}| \le C \log q \cdot
\max(q^{d-1} N^2 / |E|^2, q^{d-2})$. Proved under standard Lean axioms by combining
`card_hyperplaneExceptionalSet_le_four_mul` (when $N < |E|/2$) with the Grassmannian cardinality
bound $|\mathrm{Gr}_F(1, F^d)| \le 2 q^{d-1}$ (when $N \ge |E|/2$). -/
theorem brightGan_hyperplane_exceptional_set_le
    {d : ℕ} (hd : 2 ≤ d) (a N : ℝ) (hN : 1 < N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F] (E : Finset (Fin d → F)),
        (E.card : ℝ) = (Fintype.card F : ℝ) ^ a →
        N < (Fintype.card F : ℝ) ^ ((a + (d : ℝ) - 2) / 2) →
        ((hyperplaneExceptionalSet E N).card : ℝ) ≤
          C * Real.log (Fintype.card F) *
            max ((Fintype.card F : ℝ) ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2)
              ((Fintype.card F : ℝ) ^ (d - 2)) := by
  refine ⟨max 16 (8 * N), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro F _ _ E hE _
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  have hlog : (1 : ℝ) ≤ 2 * Real.log q := by
    have hlog2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
    linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log q := by linarith
  have hN0 : 0 ≤ N := (zero_lt_one.trans hN).le
  have hE_pos : 0 < (E.card : ℝ) := by rw [hE]; exact Real.rpow_pos_of_pos hq_pos a
  by_cases hlt : N < (E.card : ℝ) / 2
  · have hchen := card_hyperplaneExceptionalSet_le_four_mul E hN0 hlt
    have hq_pow : (1 : ℝ) ≤ q ^ (d - 2) := one_le_pow₀ (by linarith)
    have hmax : (1 : ℝ) ≤ max (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) (q ^ (d - 2)) :=
      hq_pow.trans (le_max_right _ _)
    have hC8N : 8 * N ≤ max 16 (8 * N) := le_max_right _ _
    calc ((hyperplaneExceptionalSet E N).card : ℝ)
        ≤ 4 * N := hchen
      _ ≤ 4 * N * (2 * Real.log q) := le_mul_of_one_le_right (by positivity) hlog
      _ = 8 * N * Real.log q := by ring
      _ ≤ max 16 (8 * N) * Real.log q := mul_le_mul_of_nonneg_right hC8N hlog_pos.le
      _ ≤ max 16 (8 * N) * Real.log q *
            max (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) (q ^ (d - 2)) :=
          le_mul_of_one_le_right (by positivity) hmax
  · have hE_le : (E.card : ℝ) ≤ 2 * N := by linarith
    have hEsq : (E.card : ℝ) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    have hcard_nat : (hyperplaneExceptionalSet E N).card ≤ 2 * Fintype.card F ^ (d - 1) :=
      (Finset.card_le_univ _).trans (card_grassmannian_one_le_two_mul_pow (by omega))
    have hcardR : ((hyperplaneExceptionalSet E N).card : ℝ) ≤ 2 * q ^ (d - 1) := by
      dsimp [q]; exact_mod_cast hcard_nat
    have hdiv : 2 * q ^ (d - 1) ≤ 8 * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) := by
      rw [show 8 * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) =
          (8 * q ^ (d - 1) * N ^ 2) / (E.card : ℝ) ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hE_pos)]
      nlinarith [pow_nonneg hq_pos.le (d - 1)]
    have hfrac_nn : 0 ≤ q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2 := by positivity
    have hmax : q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2 ≤
        max (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) (q ^ (d - 2)) := le_max_left _ _
    have hC16 : (16 : ℝ) ≤ max 16 (8 * N) := le_max_left _ _
    calc ((hyperplaneExceptionalSet E N).card : ℝ)
        ≤ 2 * q ^ (d - 1) := hcardR
      _ ≤ 8 * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) := hdiv
      _ ≤ 8 * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) * (2 * Real.log q) :=
          le_mul_of_one_le_right (by positivity) hlog
      _ = 16 * Real.log q * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) := by ring
      _ ≤ max 16 (8 * N) * Real.log q * (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC16 hlog_pos.le) hfrac_nn
      _ ≤ max 16 (8 * N) * Real.log q *
            max (q ^ (d - 1) * N ^ 2 / (E.card : ℝ) ^ 2) (q ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)

end StandardAxiomTheorems

end PaperLib.Grassmannian
