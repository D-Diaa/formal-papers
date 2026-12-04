module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalLineCounting
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalOrderCounting
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalSubspaces
public import Mathlib.Basic.Real.Basic

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticCounting
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Double-Counting Union Bound for Orthogonal Direct Sums

This module proves the double-counting union bound for complementary nondegenerate even-dimensional
orthogonal subspaces in finite-dimensional polar-nondegenerate quadratic spaces $(V, Q)$ over
finite fields $K$ (`3 ≤ |K|`), under standard Lean axioms:

1. `QuadraticForm.orthogonalDirectSumNonsingTerm`, `QuadraticForm.orthogonalDirectSumIsoTerm`:
   the rational union-bound terms coming from nonsingular and isotropic $1$-subspaces.
2. `QuadraticForm.orthogonal_directSum_proportion_ge_bound`: the fixed-subspace lower bound
   `1 - (T₁ + T₂) ≤ |{U' | U ⊓ U' = ⊥}| / |O_{e', σ'}(V, Q)|`, handling both characteristic $2$
   and odd characteristic.
-/

public section

namespace QuadraticForm

section DoubleCounting

/-- Nonsingular $1$-subspace union-bound term
`((q^(e/2) - σ) * (q^(e'/2) - σ')) / (q * (q^((e + e')/2) - ε))`. -/
noncomputable def orthogonalDirectSumNonsingTerm (q : ℝ) (e e' : ℕ)
    (ε σ σ' : Aschbacher.OrthogonalSign) : ℝ :=
  ((q ^ (e / 2) - (σ.intVal : ℝ)) * (q ^ (e' / 2) - (σ'.intVal : ℝ))) /
    (q * (q ^ ((e + e') / 2) - (ε.intVal : ℝ)))

/-- Definitional formula for `QuadraticForm.orthogonalDirectSumNonsingTerm`. -/
theorem orthogonalDirectSumNonsingTerm_def (q : ℝ) (e e' : ℕ)
    (ε σ σ' : Aschbacher.OrthogonalSign) :
    orthogonalDirectSumNonsingTerm q e e' ε σ σ' =
      ((q ^ (e / 2) - (σ.intVal : ℝ)) * (q ^ (e' / 2) - (σ'.intVal : ℝ))) /
        (q * (q ^ ((e + e') / 2) - (ε.intVal : ℝ))) := by rfl

/-- Isotropic $1$-subspace union-bound term
`((q^(e/2) - σ)(q^(e/2 - 1) + σ)(q^(e'/2) - σ')(q^(e'/2 - 1) + σ')) /
((q - 1)(q^((e+e')/2) - ε)(q^((e+e')/2 - 1) + ε))`. -/
noncomputable def orthogonalDirectSumIsoTerm (q : ℝ) (e e' : ℕ)
    (ε σ σ' : Aschbacher.OrthogonalSign) : ℝ :=
  ((q ^ (e / 2) - (σ.intVal : ℝ)) * (q ^ (e / 2 - 1) + (σ.intVal : ℝ)) *
      ((q ^ (e' / 2) - (σ'.intVal : ℝ)) * (q ^ (e' / 2 - 1) + (σ'.intVal : ℝ)))) /
    ((q - 1) * (q ^ ((e + e') / 2) - (ε.intVal : ℝ)) *
      (q ^ ((e + e') / 2 - 1) + (ε.intVal : ℝ)))

/-- Definitional formula for `QuadraticForm.orthogonalDirectSumIsoTerm`. -/
theorem orthogonalDirectSumIsoTerm_def (q : ℝ) (e e' : ℕ)
    (ε σ σ' : Aschbacher.OrthogonalSign) :
    orthogonalDirectSumIsoTerm q e e' ε σ σ' =
      ((q ^ (e / 2) - (σ.intVal : ℝ)) * (q ^ (e / 2 - 1) + (σ.intVal : ℝ)) *
          ((q ^ (e' / 2) - (σ'.intVal : ℝ)) * (q ^ (e' / 2 - 1) + (σ'.intVal : ℝ)))) /
        ((q - 1) * (q ^ ((e + e') / 2) - (ε.intVal : ℝ)) *
          (q ^ ((e + e') / 2 - 1) + (ε.intVal : ℝ))) := by rfl

section DoubleCountingHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def line_restrict_equiv {W : Submodule K V} {S : Set (Submodule K V)}
    {T : Set (Submodule K W)}
    (h_to : ∀ {L : Submodule K V}, L ≤ W → L ∈ S → L.comap W.subtype ∈ T)
    (h_inv : ∀ {M : Submodule K W}, M ∈ T → M.map W.subtype ∈ S) :
    {L : S // L.1 ≤ W} ≃ T where
  toFun L := ⟨L.1.1.comap W.subtype, h_to L.2 L.1.2⟩
  invFun M := ⟨⟨M.1.map W.subtype, h_inv M.2⟩, Submodule.map_subtype_le W M.1⟩
  left_inv L := Subtype.ext (Subtype.ext (by
    change Submodule.map W.subtype (Submodule.comap W.subtype L.1.1) = L.1.1
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr L.2]))
  right_inv M := Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype M.1)

private def line_restrict_iso_equiv (Q : QuadraticForm K V) (W : Submodule K V) :
    {L : orthogonalIsotropicLines Q // L.1 ≤ W} ≃ orthogonalIsotropicLines (Q.restrict W) :=
  line_restrict_equiv
    (fun hle hL ↦ by
      obtain ⟨hdim, hq⟩ := mem_orthogonalIsotropicLines_iff.mp hL
      rw [mem_orthogonalIsotropicLines_iff, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
      exact ⟨hdim, fun v hv ↦ hq v.1 hv⟩)
    (fun hM ↦ by
      obtain ⟨hdim, hq⟩ := mem_orthogonalIsotropicLines_iff.mp hM
      rw [mem_orthogonalIsotropicLines_iff,
        ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]
      exact ⟨hdim, fun v hv ↦ by
        obtain ⟨u, huM, rfl⟩ := Submodule.mem_map.mp hv; exact hq u huM⟩)

private def line_restrict_nonsing_equiv (Q : QuadraticForm K V) (W : Submodule K V) :
    {L : orthogonalNonsingularLines Q // L.1 ≤ W} ≃
      orthogonalNonsingularLines (Q.restrict W) :=
  line_restrict_equiv
    (fun hle hL ↦ by
      obtain ⟨hdim, hq⟩ := mem_orthogonalNonsingularLines_iff.mp hL
      rw [mem_orthogonalNonsingularLines_iff, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
      exact ⟨hdim, fun v hv hv0 ↦ hq v.1 hv (fun h ↦ hv0 (Subtype.ext h))⟩)
    (fun hM ↦ by
      obtain ⟨hdim, hq⟩ := mem_orthogonalNonsingularLines_iff.mp hM
      rw [mem_orthogonalNonsingularLines_iff,
        ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]
      exact ⟨hdim, fun v hv hv0 ↦ by
        obtain ⟨u, huM, rfl⟩ := Submodule.mem_map.mp hv
        exact hq u huM (fun h ↦ hv0 (by simp [h]))⟩)

private def line_restrict_sq_equiv (Q : QuadraticForm K V) (W : Submodule K V) :
    {L : orthogonalSquareLines Q // L.1 ≤ W} ≃ orthogonalSquareLines (Q.restrict W) :=
  line_restrict_equiv
    (fun hle hL ↦ by
      obtain ⟨hdim, w, hwL, hw_ne, hsq⟩ := mem_orthogonalSquareLines_iff.mp hL
      rw [mem_orthogonalSquareLines_iff, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
      exact ⟨hdim, ⟨w, hle hwL⟩, hwL, hw_ne, hsq⟩)
    (fun hM ↦ by
      obtain ⟨hdim, w, hwM, hw_ne, hsq⟩ := mem_orthogonalSquareLines_iff.mp hM
      rw [mem_orthogonalSquareLines_iff,
        ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]
      exact ⟨hdim, w.1, Submodule.mem_map_of_mem hwM, hw_ne, hsq⟩)

private def line_restrict_nsq_equiv (Q : QuadraticForm K V) (W : Submodule K V) :
    {L : orthogonalNonsquareLines Q // L.1 ≤ W} ≃ orthogonalNonsquareLines (Q.restrict W) :=
  line_restrict_equiv
    (fun hle hL ↦ by
      obtain ⟨hdim, w, hwL, hnsq⟩ := mem_orthogonalNonsquareLines_iff.mp hL
      rw [mem_orthogonalNonsquareLines_iff, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
      exact ⟨hdim, ⟨w, hle hwL⟩, hwL, hnsq⟩)
    (fun hM ↦ by
      obtain ⟨hdim, w, hwM, hnsq⟩ := mem_orthogonalNonsquareLines_iff.mp hM
      rw [mem_orthogonalNonsquareLines_iff,
        ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]
      exact ⟨hdim, w.1, Submodule.mem_map_of_mem hwM, hnsq⟩)

private lemma natCard_superset_orth_eq {Q : QuadraticForm K V} {e' : ℕ}
    {σ' : Aschbacher.OrthogonalSign} {W₁ W₂ : Submodule K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) (hmap : W₁.map g.toLinearMap = W₂) :
    Nat.card {U' : orthogonalNondegenerateSubspaces Q e' σ' // W₁ ≤ U'.1} =
      Nat.card {U' : orthogonalNondegenerateSubspaces Q e' σ' // W₂ ≤ U'.1} := by
  have hginv : g⁻¹ ∈ Aschbacher.orthogonalSubgroup Q := (Aschbacher.orthogonalSubgroup Q).inv_mem hg
  refine Nat.card_congr
    { toFun := fun U' ↦ ⟨⟨U'.1.1.map g.toLinearMap,
        map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup hg U'.1.2⟩,
        hmap ▸ Submodule.map_mono U'.2⟩
      invFun := fun U' ↦ ⟨⟨U'.1.1.map g⁻¹.toLinearMap,
        map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup hginv U'.1.2⟩, by
          intro x hx
          refine Submodule.mem_map.mpr ⟨g x, U'.2 (hmap ▸ Submodule.mem_map_of_mem hx), ?_⟩
          exact g.symm_apply_apply x⟩
      left_inv := fun U' ↦ Subtype.ext (Subtype.ext (by
        change (U'.1.1.map g.toLinearMap).map g.symm.toLinearMap = U'.1.1
        rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]))
      right_inv := fun U' ↦ Subtype.ext (Subtype.ext (by
        change (U'.1.1.map g.symm.toLinearMap).map g.toLinearMap = U'.1.1
        rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id])) }

private lemma natCard_subset_orth_eq {Q : QuadraticForm K V} (S : Set (Submodule K V))
    (hS : ∀ (g : V ≃ₗ[K] V), g ∈ Aschbacher.orthogonalSubgroup Q → ∀ L ∈ S,
      L.map g.toLinearMap ∈ S) {U'₁ U'₂ : Submodule K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) (hmap : U'₁.map g.toLinearMap = U'₂) :
    Nat.card {L : S // L.1 ≤ U'₁} = Nat.card {L : S // L.1 ≤ U'₂} := by
  have hginv : g⁻¹ ∈ Aschbacher.orthogonalSubgroup Q := (Aschbacher.orthogonalSubgroup Q).inv_mem hg
  refine Nat.card_congr
    { toFun := fun L ↦ ⟨⟨L.1.1.map g.toLinearMap, hS g hg L.1.1 L.1.2⟩,
        hmap ▸ Submodule.map_mono L.2⟩
      invFun := fun L ↦ ⟨⟨L.1.1.map g⁻¹.toLinearMap, hS g⁻¹ hginv L.1.1 L.1.2⟩, by
        intro x hx
        obtain ⟨y, hyL, hy_eq⟩ := Submodule.mem_map.mp hx
        obtain ⟨z, hzU1, hz_eq⟩ := Submodule.mem_map.mp (hmap ▸ L.2 hyL)
        have hzx : z = x := by
          calc z = g.symm (g z) := (g.symm_apply_apply z).symm
            _ = g.symm y := congrArg g.symm hz_eq
            _ = x := hy_eq
        exact hzx ▸ hzU1⟩
      left_inv := fun L ↦ Subtype.ext (Subtype.ext (by
        change (L.1.1.map g.toLinearMap).map g.symm.toLinearMap = L.1.1
        rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]))
      right_inv := fun L ↦ Subtype.ext (Subtype.ext (by
        change (L.1.1.map g.symm.toLinearMap).map g.toLinearMap = L.1.1
        rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id])) }

private lemma card_prod_subtype_left {α β : Type*} [Fintype α] {P : α → β → Prop}
    [Fintype {p : α × β // P p.1 p.2}] [∀ a, Fintype {b : β // P a b}] {c : ℕ}
    (hc : ∀ a : α, Fintype.card {b : β // P a b} = c) :
    Fintype.card {p : α × β // P p.1 p.2} = Fintype.card α * c := by
  let e : {p : α × β // P p.1 p.2} ≃ Σ a : α, {b : β // P a b} :=
    ⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun a _ ↦ hc a]
  simp

private lemma card_prod_subtype_right {α β : Type*} [Fintype β] {P : α → β → Prop}
    [Fintype {p : α × β // P p.1 p.2}] [∀ b, Fintype {a : α // P a b}] {c : ℕ}
    (hc : ∀ b : β, Fintype.card {a : α // P a b} = c) :
    Fintype.card {p : α × β // P p.1 p.2} = Fintype.card β * c := by
  let e : {p : α × β // P p.1 p.2} ≃ Σ b : β, {a : α // P a b} :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun p ↦ ⟨(p.2.1, p.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun b _ ↦ hc b]
  simp

variable [Finite K] [FiniteDimensional K V]

private lemma card_incidence_subspace_eq_of_transitive
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {e' : ℕ} (he' : Even e') {σ' : Aschbacher.OrthogonalSign}
    (S : Set (Submodule K V))
    (hS_inv : ∀ (g : V ≃ₗ[K] V), g ∈ Aschbacher.orthogonalSubgroup Q → ∀ L ∈ S,
      L.map g.toLinearMap ∈ S)
    (hS_trans : ∀ L₁ ∈ S, ∀ L₂ ∈ S, ∃ g ∈ Aschbacher.orthogonalSubgroup Q, L₁.map g.toLinearMap =
      L₂)
    (L₀ : S) (U : Submodule K V) (U'0 : orthogonalNondegenerateSubspaces Q e' σ') :
    (Nat.card {p : {L : S // L.1 ≤ U} × orthogonalNondegenerateSubspaces Q e' σ' //
        p.1.1.1 ≤ p.2.1} : ℝ) * (Nat.card S : ℝ) =
      (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ) *
        ((Nat.card {L : S // L.1 ≤ U} : ℝ) *
          (Nat.card {L : S // L.1 ≤ U'0.1} : ℝ)) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite V
  let Ne' := orthogonalNondegenerateSubspaces Q e' σ'
  let SU := {L : S // L.1 ≤ U}
  let PSU := {p : SU × Ne' // p.1.1.1 ≤ p.2.1}
  let PS := {p : S × Ne' // p.1.1 ≤ p.2.1}
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite Ne'
  let _ := Fintype.ofFinite SU
  let _ := Fintype.ofFinite PSU
  let _ := Fintype.ofFinite PS
  have hS_fib (L₁ L₂ : S) :
      Fintype.card {U' : Ne' // L₁.1 ≤ U'.1} = Fintype.card {U' : Ne' // L₂.1 ≤ U'.1} := by
    obtain ⟨g, hg, hmap⟩ := hS_trans L₁.1 L₁.2 L₂.1 L₂.2
    simp only [← Nat.card_eq_fintype_card]
    exact natCard_superset_orth_eq hg hmap
  have hU'_fib (U'₁ U'₂ : Ne') :
      Fintype.card {L : S // L.1 ≤ U'₁.1} = Fintype.card {L : S // L.1 ≤ U'₂.1} := by
    obtain ⟨g, hg, hmap⟩ := exists_orthogonalSubgroup_map_eq hQ he' U'₁.2 U'₂.2
    simp only [← Nat.card_eq_fintype_card]
    exact natCard_subset_orth_eq S hS_inv hg hmap
  have hPSU := card_prod_subtype_left (P := fun (L : SU) (U' : Ne') ↦ L.1.1 ≤ U'.1)
    (fun L ↦ hS_fib L.1 L₀)
  have hPSL := card_prod_subtype_left (P := fun (L : S) (U' : Ne') ↦ L.1 ≤ U'.1)
    (fun L ↦ hS_fib L L₀)
  have hPSR := card_prod_subtype_right (P := fun (L : S) (U' : Ne') ↦ L.1 ≤ U'.1)
    (fun U' ↦ hU'_fib U' U'0)
  simp only [← Nat.card_eq_fintype_card] at hPSU hPSL hPSR
  have hPSU_R : (Nat.card PSU : ℝ) =
      (Nat.card SU : ℝ) * (Nat.card {U' : Ne' // L₀.1 ≤ U'.1} : ℝ) := by exact_mod_cast hPSU
  have hPSL_R : (Nat.card PS : ℝ) =
      (Nat.card S : ℝ) * (Nat.card {U' : Ne' // L₀.1 ≤ U'.1} : ℝ) := by exact_mod_cast hPSL
  have hPSR_R : (Nat.card PS : ℝ) =
      (Nat.card Ne' : ℝ) * (Nat.card {L : S // L.1 ≤ U'0.1} : ℝ) := by exact_mod_cast hPSR
  rw [hPSU_R, mul_right_comm, mul_assoc, ← hPSL_R, hPSR_R]; dsimp only [SU, Ne']; ring

end DoubleCountingHelpers

/-- **Double-counting union bound** (`1 - (T₁ + T₂) ≤ ρ`): for any nondegenerate `e`-subspace
`U` of sign `σ` in a polar-nondegenerate space `(V, Q)` of dimension `e + e'` over a finite field
`K` with `3 ≤ |K|` (`e, e' ≥ 2` even, `σ, σ' ≠ .zero`), the proportion of complements
`U' ∈ orthogonalNondegenerateSubspaces Q e' σ'` disjoint from `U` is at least
`1 - (orthogonalDirectSumNonsingTerm q e e' ε σ σ' + orthogonalDirectSumIsoTerm q e e' ε σ σ')`. -/
theorem orthogonal_directSum_proportion_ge_bound {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hcard : 3 ≤ Nat.card K) {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {e e' : ℕ} (he : Even e) (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') {σ σ' : Aschbacher.OrthogonalSign}
    (_hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    1 - (orthogonalDirectSumNonsingTerm (Nat.card K : ℝ) e e' Q.orthogonalSign σ σ' +
        orthogonalDirectSumIsoTerm (Nat.card K : ℝ) e e' Q.orthogonalSign σ σ') ≤
      (Nat.card {U' : orthogonalNondegenerateSubspaces Q e' σ' // U ⊓ U'.1 = ⊥} : ℝ) /
        (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite V
  let q : ℝ := (Nat.card K : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hcard
  have hq0 : q ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  let m := (e + e') / 2
  let a := e / 2
  let b := e' / 2
  have hm_eq : Module.finrank K V = 2 * m := by
    rcases he with ⟨x, hx⟩; rcases he' with ⟨y, hy⟩; omega
  have ha_eq : e = 2 * a := by rcases he with ⟨x, hx⟩; omega
  have hb_eq : e' = 2 * b := by rcases he' with ⟨y, hy⟩; omega
  have hm2 : 2 ≤ m := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hm_sum : m = a + b := by omega
  have hpow_m : q ^ (m - 1) = q * (q ^ (a - 1) * q ^ (b - 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hden_V : 0 < q ^ m - (Q.orthogonalSign.intVal : ℝ) := by
    have hq2 : (9 : ℝ) ≤ q ^ m :=
      (by norm_num : (9 : ℝ) = 3 ^ 2).trans_le
        ((pow_le_pow_left₀ (by norm_num) hq3 2).trans (pow_le_pow_right₀ (by linarith) hm2))
    have hs1 : (Q.orthogonalSign.intVal : ℝ) ≤ 1 := by
      exact_mod_cast (by cases Q.orthogonalSign <;> simp : Q.orthogonalSign.intVal ≤ 1)
    linarith
  have hden_V2 : 0 < q ^ (m - 1) + (Q.orthogonalSign.intVal : ℝ) := by
    have hq1 : (3 : ℝ) ≤ q ^ (m - 1) :=
      (by norm_num : (3 : ℝ) = 3 ^ 1).trans_le
        ((pow_le_pow_left₀ (by norm_num) hq3 1).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    have hs1 : (-1 : ℝ) ≤ Q.orthogonalSign.intVal := by
      exact_mod_cast (by cases Q.orthogonalSign <;> simp : -1 ≤ Q.orthogonalSign.intVal)
    linarith
  obtain ⟨U'0_sub, hU'0⟩ := exists_mem_orthogonalNondegenerateSubspaces hQ he' (by omega) hσ'
    (fun _ ↦ by omega) (fun _ ↦ by omega)
  let U'0 : orthogonalNondegenerateSubspaces Q e' σ' := ⟨U'0_sub, hU'0⟩
  have hU_dim := finrank_of_mem_orthogonalNondegenerateSubspaces hU
  have hU_nd := restrict_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces hU
  have hU_sig := orthogonalSign_of_mem_orthogonalNondegenerateSubspaces hU
  have hU'0_dim := finrank_of_mem_orthogonalNondegenerateSubspaces U'0.2
  have hU'0_nd := restrict_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces U'0.2
  have hU'0_sig := orthogonalSign_of_mem_orthogonalNondegenerateSubspaces U'0.2
  let Ne' := orthogonalNondegenerateSubspaces Q e' σ'
  let I1 := orthogonalIsotropicLines Q
  let Bad := {U' : Ne' // ¬ U ⊓ U'.1 = ⊥}
  let Good := {U' : Ne' // U ⊓ U'.1 = ⊥}
  let _ := Fintype.ofFinite Ne'
  let _ := Fintype.ofFinite I1
  let _ := Fintype.ofFinite Bad
  let _ := Fintype.ofFinite Good
  obtain ⟨v0, _, hv0_ne, hQv0, _, _⟩ := exists_hyperbolicPair hQ (Or.inl (by omega))
  let Liso0 : I1 := ⟨Submodule.span K {v0}, mem_orthogonalIsotropicLines_iff.mpr
    ⟨finrank_span_singleton hv0_ne, fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz; simp [Q.map_smul, hQv0]⟩⟩
  let PIU := {p : {L : I1 // L.1 ≤ U} × Ne' // p.1.1.1 ≤ p.2.1}
  let _ := Fintype.ofFinite {L : I1 // L.1 ≤ U}
  let _ := Fintype.ofFinite PIU
  have hPI_eq := card_incidence_subspace_eq_of_transitive hQ he' I1
    (fun _ hg _ hL ↦ map_mem_orthogonalIsotropicLines hg hL)
    (fun _ h1 _ h2 ↦ exists_orthogonalSubgroup_map_eq_isotropic hQ h1 h2) Liso0 U U'0
  have hI1_V : (Nat.card I1 : ℝ) = ((q ^ m - (Q.orthogonalSign.intVal : ℝ)) *
      (q ^ (m - 1) + (Q.orthogonalSign.intVal : ℝ))) / (q - 1) :=
    natCard_orthogonalIsotropicLines hQ (by omega) hm_eq
  have hI1_U : (Nat.card {L : I1 // L.1 ≤ U} : ℝ) =
      ((q ^ a - (σ.intVal : ℝ)) * (q ^ (a - 1) + (σ.intVal : ℝ))) / (q - 1) := by
    rw [Nat.card_congr (line_restrict_iso_equiv Q U),
      natCard_orthogonalIsotropicLines hU_nd ha1 (hU_dim.trans ha_eq), hU_sig]
  have hI1_U'0 : (Nat.card {L : I1 // L.1 ≤ U'0.1} : ℝ) =
      ((q ^ b - (σ'.intVal : ℝ)) * (q ^ (b - 1) + (σ'.intVal : ℝ))) / (q - 1) := by
    rw [Nat.card_congr (line_restrict_iso_equiv Q U'0.1),
      natCard_orthogonalIsotropicLines hU'0_nd hb1 (hU'0_dim.trans hb_eq), hU'0_sig]
  have hI1_pos : (0 : ℝ) < (Nat.card I1 : ℝ) := by
    rw [hI1_V]; exact div_pos (mul_pos hden_V hden_V2) (by linarith)
  have hPIU_real : (Nat.card PIU : ℝ) = (Nat.card Ne' : ℝ) *
      orthogonalDirectSumIsoTerm q e e' Q.orthogonalSign σ σ' := by
    apply mul_right_cancel₀ hI1_pos.ne'
    rw [hPI_eq, hI1_U, hI1_U'0, hI1_V, orthogonalDirectSumIsoTerm_def,
      show e / 2 = a from rfl, show e' / 2 = b from rfl, show (e + e') / 2 = m from rfl]
    dsimp only [Ne']
    field_simp [hqm1, hden_V.ne', hden_V2.ne']
  have hex_vec (U' : Bad) : ∃ v : V, v ∈ U ⊓ U'.1.1 ∧ v ≠ 0 := (Submodule.ne_bot_iff _).mp U'.2
  have hNe'_pos : (0 : ℝ) < (Nat.card Ne' : ℝ) := by
    have : Nonempty Ne' := ⟨U'0⟩
    exact_mod_cast Nat.card_pos (α := Ne')
  have hpart : (Nat.card Good : ℝ) + (Nat.card Bad : ℝ) = (Nat.card Ne' : ℝ) := by
    exact_mod_cast (by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (fun U' : Ne' ↦ U ⊓ U'.1 = ⊥)) :
      Nat.card Good + Nat.card Bad = Nat.card Ne')
  have h_fin (hBad_le : (Nat.card Bad : ℝ) ≤ (Nat.card Ne' : ℝ) *
      (orthogonalDirectSumNonsingTerm q e e' Q.orthogonalSign σ σ' +
        orthogonalDirectSumIsoTerm q e e' Q.orthogonalSign σ σ')) :
      1 - (orthogonalDirectSumNonsingTerm q e e' Q.orthogonalSign σ σ' +
        orthogonalDirectSumIsoTerm q e e' Q.orthogonalSign σ σ') ≤
        (Nat.card Good : ℝ) / (Nat.card Ne' : ℝ) := by
    rw [le_div_iff₀ hNe'_pos]; linarith
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    let N1 := orthogonalNonsingularLines Q
    let PNU := {p : {L : N1 // L.1 ≤ U} × Ne' // p.1.1.1 ≤ p.2.1}
    let _ := Fintype.ofFinite N1
    let _ := Fintype.ofFinite {L : N1 // L.1 ≤ U}
    let _ := Fintype.ofFinite PNU
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by rw [hm_eq, hm_sum]; omega)
    obtain ⟨w_an, hw_an⟩ := exists_anisotropic_of_polarBilin_nondegenerate hQ
    have hw_an0 : w_an ≠ 0 := fun h ↦ hw_an (by simp [h])
    let Lns0 : N1 := ⟨Submodule.span K {w_an}, mem_orthogonalNonsingularLines_iff.mpr
      ⟨finrank_span_singleton hw_an0, fun z hz hz0 hQz ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hc0 : c ≠ 0 := fun h ↦ hz0 (by simp [h])
        rw [Q.map_smul, smul_eq_mul] at hQz
        exact hw_an ((mul_eq_zero.mp hQz).resolve_left (mul_ne_zero hc0 hc0))⟩⟩
    have hPN_eq := card_incidence_subspace_eq_of_transitive hQ he' N1
      (fun _ hg _ hL ↦ map_mem_orthogonalNonsingularLines hg hL)
      (fun _ h1 _ h2 ↦ exists_orthogonalSubgroup_map_eq_nonsingular_charTwo hQ h1 h2) Lns0 U U'0
    have hN1_V : (Nat.card N1 : ℝ) = q ^ (m - 1) * (q ^ m - (Q.orthogonalSign.intVal : ℝ)) :=
      natCard_orthogonalNonsingularLines hQ (by omega) hm_eq
    have hN1_U : (Nat.card {L : N1 // L.1 ≤ U} : ℝ) =
        q ^ (a - 1) * (q ^ a - (σ.intVal : ℝ)) := by
      rw [Nat.card_congr (line_restrict_nonsing_equiv Q U),
        natCard_orthogonalNonsingularLines hU_nd ha1 (hU_dim.trans ha_eq), hU_sig]
    have hN1_U'0 : (Nat.card {L : N1 // L.1 ≤ U'0.1} : ℝ) =
        q ^ (b - 1) * (q ^ b - (σ'.intVal : ℝ)) := by
      rw [Nat.card_congr (line_restrict_nonsing_equiv Q U'0.1),
        natCard_orthogonalNonsingularLines hU'0_nd hb1 (hU'0_dim.trans hb_eq), hU'0_sig]
    have hN1_pos : (0 : ℝ) < (Nat.card N1 : ℝ) := by
      rw [hN1_V]; exact mul_pos (pow_pos (by linarith) _) hden_V
    have hPNU_real : (Nat.card PNU : ℝ) = (Nat.card Ne' : ℝ) *
        orthogonalDirectSumNonsingTerm q e e' Q.orthogonalSign σ σ' := by
      apply mul_right_cancel₀ hN1_pos.ne'
      rw [hPN_eq, hN1_U, hN1_U'0, hN1_V, orthogonalDirectSumNonsingTerm_def,
        show e / 2 = a from rfl, show e' / 2 = b from rfl, show (e + e') / 2 = m from rfl,
        hpow_m]
      dsimp only [Ne']
      field_simp [hq0, hden_V.ne', pow_ne_zero (a - 1) hq0, pow_ne_zero (b - 1) hq0]
    let injBad : Bad → PNU ⊕ PIU := fun U' ↦
      let v := Classical.choose (hex_vec U')
      let hv := Classical.choose_spec (hex_vec U')
      let L := Submodule.span K {v}
      let hL_dim : Module.finrank K L = 1 := finrank_span_singleton hv.2
      let hLU : L ≤ U := (Submodule.span_singleton_le_iff_mem v U).mpr hv.1.1
      let hLU' : L ≤ U'.1.1 := (Submodule.span_singleton_le_iff_mem v U'.1.1).mpr hv.1.2
      if hn : L ∈ N1 then Sum.inl ⟨(⟨⟨L, hn⟩, hLU⟩, U'.1), hLU'⟩
      else Sum.inr ⟨(⟨⟨L, (mem_orthogonalIsotropicLines_or_nonsingular hL_dim).resolve_right hn⟩,
        hLU⟩, U'.1), hLU'⟩
    have hinj : Function.Injective injBad := fun U₁' U₂' heq ↦ by
      dsimp only [injBad] at heq
      split_ifs at heq with h1 h2
      · exact Subtype.ext (congrArg (fun x : PNU ↦ x.1.2) (Sum.inl.inj heq))
      · exact Subtype.ext (congrArg (fun x : PIU ↦ x.1.2) (Sum.inr.inj heq))
    have hle : (Nat.card Bad : ℝ) ≤ (Nat.card PNU : ℝ) + (Nat.card PIU : ℝ) := by
      exact_mod_cast ((Nat.card_le_card_of_injective injBad hinj).trans_eq Nat.card_sum)
    exact h_fin (by linarith)
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    let Sq1 := orthogonalSquareLines Q
    let Nsq1 := orthogonalNonsquareLines Q
    let PSqU := {p : {L : Sq1 // L.1 ≤ U} × Ne' // p.1.1.1 ≤ p.2.1}
    let PNsqU := {p : {L : Nsq1 // L.1 ≤ U} × Ne' // p.1.1.1 ≤ p.2.1}
    let _ := Fintype.ofFinite Sq1
    let _ := Fintype.ofFinite Nsq1
    let _ := Fintype.ofFinite {L : Sq1 // L.1 ≤ U}
    let _ := Fintype.ofFinite {L : Nsq1 // L.1 ≤ U}
    let _ := Fintype.ofFinite PSqU
    let _ := Fintype.ofFinite PNsqU
    have hSq_V : (Nat.card Sq1 : ℝ) = q ^ (m - 1) * (q ^ m - (Q.orthogonalSign.intVal : ℝ)) / 2 :=
      natCard_orthogonalSquareLines hQ (by omega) hm_eq
    have hNsq_V : (Nat.card Nsq1 : ℝ) =
        q ^ (m - 1) * (q ^ m - (Q.orthogonalSign.intVal : ℝ)) / 2 :=
      natCard_orthogonalNonsquareLines hQ (by omega) hm_eq
    have hSq_pos : (0 : ℝ) < (Nat.card Sq1 : ℝ) := by
      rw [hSq_V]; exact div_pos (mul_pos (pow_pos (by linarith) _) hden_V) (by norm_num)
    have hNsq_pos : (0 : ℝ) < (Nat.card Nsq1 : ℝ) := by
      rw [hNsq_V]; exact div_pos (mul_pos (pow_pos (by linarith) _) hden_V) (by norm_num)
    obtain ⟨Lsq0⟩ := (Nat.card_pos_iff.mp (by exact_mod_cast hSq_pos : 0 < Nat.card Sq1)).1
    obtain ⟨Lnsq0⟩ := (Nat.card_pos_iff.mp (by exact_mod_cast hNsq_pos : 0 < Nat.card Nsq1)).1
    have hPSq_eq := card_incidence_subspace_eq_of_transitive hQ he' Sq1
      (fun _ hg _ hL ↦ map_mem_orthogonalSquareLines hg hL)
      (fun _ h1 _ h2 ↦ exists_orthogonalSubgroup_map_eq_square hQ h1 h2) Lsq0 U U'0
    have hPNsq_eq := card_incidence_subspace_eq_of_transitive hQ he' Nsq1
      (fun _ hg _ hL ↦ map_mem_orthogonalNonsquareLines hg hL)
      (fun _ h1 _ h2 ↦ exists_orthogonalSubgroup_map_eq_nonsquare hQ h1 h2) Lnsq0 U U'0
    have hSq_U : (Nat.card {L : Sq1 // L.1 ≤ U} : ℝ) =
        q ^ (a - 1) * (q ^ a - (σ.intVal : ℝ)) / 2 := by
      rw [Nat.card_congr (line_restrict_sq_equiv Q U),
        natCard_orthogonalSquareLines hU_nd ha1 (hU_dim.trans ha_eq), hU_sig]
    have hSq_U'0 : (Nat.card {L : Sq1 // L.1 ≤ U'0.1} : ℝ) =
        q ^ (b - 1) * (q ^ b - (σ'.intVal : ℝ)) / 2 := by
      rw [Nat.card_congr (line_restrict_sq_equiv Q U'0.1),
        natCard_orthogonalSquareLines hU'0_nd hb1 (hU'0_dim.trans hb_eq), hU'0_sig]
    have hNsq_U : (Nat.card {L : Nsq1 // L.1 ≤ U} : ℝ) =
        q ^ (a - 1) * (q ^ a - (σ.intVal : ℝ)) / 2 := by
      rw [Nat.card_congr (line_restrict_nsq_equiv Q U),
        natCard_orthogonalNonsquareLines hU_nd ha1 (hU_dim.trans ha_eq), hU_sig]
    have hNsq_U'0 : (Nat.card {L : Nsq1 // L.1 ≤ U'0.1} : ℝ) =
        q ^ (b - 1) * (q ^ b - (σ'.intVal : ℝ)) / 2 := by
      rw [Nat.card_congr (line_restrict_nsq_equiv Q U'0.1),
        natCard_orthogonalNonsquareLines hU'0_nd hb1 (hU'0_dim.trans hb_eq), hU'0_sig]
    have hPSqU_real : (Nat.card PSqU : ℝ) = (Nat.card Ne' : ℝ) *
        orthogonalDirectSumNonsingTerm q e e' Q.orthogonalSign σ σ' / 2 := by
      apply mul_right_cancel₀ hSq_pos.ne'
      rw [hPSq_eq, hSq_U, hSq_U'0, hSq_V, orthogonalDirectSumNonsingTerm_def,
        show e / 2 = a from rfl, show e' / 2 = b from rfl, show (e + e') / 2 = m from rfl,
        hpow_m]
      dsimp only [Ne']
      field_simp [hq0, hden_V.ne', pow_ne_zero (a - 1) hq0, pow_ne_zero (b - 1) hq0]
    have hPNsqU_real : (Nat.card PNsqU : ℝ) = (Nat.card Ne' : ℝ) *
        orthogonalDirectSumNonsingTerm q e e' Q.orthogonalSign σ σ' / 2 := by
      apply mul_right_cancel₀ hNsq_pos.ne'
      rw [hPNsq_eq, hNsq_U, hNsq_U'0, hNsq_V, orthogonalDirectSumNonsingTerm_def,
        show e / 2 = a from rfl, show e' / 2 = b from rfl, show (e + e') / 2 = m from rfl,
        hpow_m]
      dsimp only [Ne']
      field_simp [hq0, hden_V.ne', pow_ne_zero (a - 1) hq0, pow_ne_zero (b - 1) hq0]
    let injBad : Bad → (PSqU ⊕ PNsqU) ⊕ PIU := fun U' ↦
      let v := Classical.choose (hex_vec U')
      let hv := Classical.choose_spec (hex_vec U')
      let L := Submodule.span K {v}
      let hL_dim : Module.finrank K L = 1 := finrank_span_singleton hv.2
      let hLU : L ≤ U := (Submodule.span_singleton_le_iff_mem v U).mpr hv.1.1
      let hLU' : L ≤ U'.1.1 := (Submodule.span_singleton_le_iff_mem v U'.1.1).mpr hv.1.2
      if hns : L ∈ orthogonalNonsingularLines Q then
        if hsq : L ∈ Sq1 then Sum.inl (Sum.inl ⟨(⟨⟨L, hsq⟩, hLU⟩, U'.1), hLU'⟩)
        else Sum.inl (Sum.inr ⟨(⟨⟨L,
          (mem_orthogonalSquareLines_or_nonsquare hns).resolve_left hsq⟩, hLU⟩, U'.1), hLU'⟩)
      else Sum.inr ⟨(⟨⟨L, (mem_orthogonalIsotropicLines_or_nonsingular hL_dim).resolve_right hns⟩,
        hLU⟩, U'.1), hLU'⟩
    have hinj : Function.Injective injBad := fun U₁' U₂' heq ↦ by
      dsimp only [injBad] at heq
      split_ifs at heq with hns1 hsq1 hns2 hsq2 hns2' hsq2'
      · exact Subtype.ext (congrArg (fun x : PSqU ↦ x.1.2) (Sum.inl.inj (Sum.inl.inj heq)))
      · exact absurd (Sum.inl.inj heq) Sum.inl_ne_inr
      · exact absurd (Sum.inl.inj heq) Sum.inr_ne_inl
      · exact Subtype.ext (congrArg (fun x : PNsqU ↦ x.1.2) (Sum.inr.inj (Sum.inl.inj heq)))
      · exact Subtype.ext (congrArg (fun x : PIU ↦ x.1.2) (Sum.inr.inj heq))
    have hle : (Nat.card Bad : ℝ) ≤
        (Nat.card PSqU : ℝ) + (Nat.card PNsqU : ℝ) + (Nat.card PIU : ℝ) := by
      have hc := (Nat.card_le_card_of_injective injBad hinj).trans_eq Nat.card_sum
      rw [Nat.card_sum] at hc
      exact_mod_cast hc
    exact h_fin (by linarith)

end DoubleCounting

end QuadraticForm
