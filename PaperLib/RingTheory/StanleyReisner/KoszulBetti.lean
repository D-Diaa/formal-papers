module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import Mathlib.Data.Set.PowersetCard

import PaperLib.RingTheory.GradedResolution.MinimalResolution
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Koszul Homology Characterization of Polynomial Graded Betti Numbers

Over a field `k` and a finite linearly ordered variable type `V`, this module constructs the
internal-degree-`j` Koszul chain complex of any internally `ℤ`-graded `MvPolynomial V k`-module `M`
and proves under standard Lean axioms that its homology dimensions compute `TauCeti.polyBetti`.

## Main declarations

* `MvPolynomial.koszulFinsetSign`, `MvPolynomial.koszulMultidegreeIndicator`,
  `MvPolynomial.KoszulSubsetIdx`, `MvPolynomial.KoszulSubsetChain`,
  `MvPolynomial.koszulSubsetBoundary`, `MvPolynomial.KoszulSubsetHomology`,
  `MvPolynomial.subsingleton_koszulSubsetHomology_of_mem`, `MvPolynomial.homologyEquivPi`.
* `MvPolynomial.koszulDegreeChain`, `MvPolynomial.koszulDegreeBoundary`,
  `MvPolynomial.koszulDegreeOutBoundary`, `MvPolynomial.koszulDegreeHomology`,
  `MvPolynomial.koszulDegreeHomologyZeroEquiv`, `MvPolynomial.koszulDegreeChainMap`,
  `MvPolynomial.koszulDegreeHomologyEquivOfIso`.
* `MvPolynomial.subsingleton_koszulDegreeHomology_free_succ`,
  `MvPolynomial.finrank_koszulDegreeHomology_free_zero`,
  `MvPolynomial.polyBetti_eq_finrank_koszulDegreeHomology`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace MvPolynomial

open CategoryTheory TauCeti

/-! ### 1. Alternating finset signs and squarefree multidegree indicators -/

section SignsAndIndicators
universe u
/-- Alternating Koszul sign `(-1)^|{x ∈ s | x < v}|` in `k` associated to `s : Finset V` and
`v : V` under a linear order on `V`. -/
def koszulFinsetSign (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : k :=
  (-1 : k) ^ (s.filter (· < v)).card
/-- Definitional formula for `MvPolynomial.koszulFinsetSign`. -/
theorem koszulFinsetSign_def (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) :
    koszulFinsetSign k s v = (-1 : k) ^ (s.filter (· < v)).card := rfl
/-- Inserting `v` into `s` does not alter `{x ∈ s | x < v}`, hence preserves `koszulFinsetSign`. -/
@[simp, grind =]
theorem koszulFinsetSign_insert_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) :
    koszulFinsetSign k (insert v s) v = koszulFinsetSign k s v := by
  rw [koszulFinsetSign_def, koszulFinsetSign_def]; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hxv⟩ ↦ ⟨h.resolve_left hxv.ne, hxv⟩, fun ⟨h, hxv⟩ ↦ ⟨Or.inr h, hxv⟩⟩
/-- Erasing `v` from `s` does not alter `{x ∈ s | x < v}`, hence preserves `koszulFinsetSign`. -/
@[simp, grind =]
theorem koszulFinsetSign_erase_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : koszulFinsetSign k (s.erase v) v = koszulFinsetSign k s v := by
  rw [koszulFinsetSign_def, koszulFinsetSign_def]; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hxv⟩ ↦ ⟨hx, hxv⟩, fun ⟨hx, hxv⟩ ↦ ⟨⟨hxv.ne, hx⟩, hxv⟩⟩
/-- Every `koszulFinsetSign` squares to `1`. -/
@[simp, grind =]
theorem koszulFinsetSign_mul_self (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) (v : V) : koszulFinsetSign k s v * koszulFinsetSign k s v = 1 := by
  rw [koszulFinsetSign_def, ← pow_add, ← two_mul, pow_mul]; simp
private theorem koszulFinsetSign_insert_of_lt (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    {s : Finset V} {u v : V} (hu : u ∉ s) (huv : u < v) :
    koszulFinsetSign k (insert u s) v = -koszulFinsetSign k s v := by
  have hflt : (insert u s).filter (· < v) = insert u (s.filter (· < v)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxv⟩ ↦ hx.elim Or.inl fun hxs ↦ Or.inr ⟨hxs, hxv⟩,
      fun hx ↦ hx.elim (fun hxu ↦ ⟨Or.inl hxu, hxu ▸ huv⟩) fun ⟨hxs, hxv⟩ ↦ ⟨Or.inr hxs, hxv⟩⟩
  have hunot : u ∉ s.filter (· < v) := fun h ↦ hu (Finset.mem_filter.mp h).1
  rw [koszulFinsetSign_def, koszulFinsetSign_def, hflt, Finset.card_insert_of_notMem hunot,
    pow_succ, mul_neg_one]
private theorem koszulFinsetSign_insert_of_gt (k : Type u) [Ring k] {V : Type*} [LinearOrder V]
    (s : Finset V) {u v : V} (hvu : v < u) :
    koszulFinsetSign k (insert u s) v = koszulFinsetSign k s v := by
  have hflt : (insert u s).filter (· < v) = s.filter (· < v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxv⟩ ↦ ⟨hx.resolve_left fun hxu ↦ (hvu.trans (hxu ▸ hxv)).false, hxv⟩,
      fun ⟨hxs, hxv⟩ ↦ ⟨Or.inr hxs, hxv⟩⟩
  rw [koszulFinsetSign_def, koszulFinsetSign_def, hflt]
private theorem koszulFinsetSign_swap_neg (k : Type u) [CommRing k] {V : Type*} [LinearOrder V]
    {s : Finset V} {u v : V} (hu : u ∉ s) (huv : u < v) :
    koszulFinsetSign k s u * koszulFinsetSign k (insert u s) v =
      -(koszulFinsetSign k s v * koszulFinsetSign k (insert v s) u) := by
  rw [koszulFinsetSign_insert_of_lt k hu huv, koszulFinsetSign_insert_of_gt k s huv, mul_neg,
    mul_comm]
private theorem koszulFinsetSign_homotopy_cancel (k : Type u) [CommRing k] {V : Type*}
    [LinearOrder V] {s₀ : Finset V} {v₀ v : V} (hv₀ : v₀ ∉ s₀) (hv : v ∉ s₀) (hne : v ≠ v₀) :
    koszulFinsetSign k (insert v₀ s₀) v * koszulFinsetSign k (insert v s₀) v₀ +
      koszulFinsetSign k s₀ v₀ * koszulFinsetSign k s₀ v = 0 := by
  rcases lt_trichotomy v₀ v with hlt | rfl | hgt
  · rw [koszulFinsetSign_insert_of_lt k hv₀ hlt, koszulFinsetSign_insert_of_gt k s₀ hlt,
      neg_mul, mul_comm (koszulFinsetSign k s₀ v), neg_add_cancel]
  · exact absurd rfl hne
  · rw [koszulFinsetSign_insert_of_gt k s₀ hgt, koszulFinsetSign_insert_of_lt k hv hgt,
      mul_neg, mul_comm (koszulFinsetSign k s₀ v), neg_add_cancel]
/-- Squarefree multidegree indicator `∑ u ∈ s, Finsupp.single u 1 : V →₀ ℕ` of `s : Finset V`. -/
noncomputable def koszulMultidegreeIndicator {V : Type*} (s : Finset V) : V →₀ ℕ :=
  ∑ u ∈ s, Finsupp.single u 1
/-- Definitional formula for `MvPolynomial.koszulMultidegreeIndicator`. -/
theorem koszulMultidegreeIndicator_def {V : Type*} (s : Finset V) :
    koszulMultidegreeIndicator s = ∑ u ∈ s, Finsupp.single u 1 := rfl
/-- Evaluating `koszulMultidegreeIndicator s` at `v` gives `1` if `v ∈ s` and `0` otherwise. -/
@[simp, grind =]
theorem koszulMultidegreeIndicator_apply {V : Type*} [DecidableEq V] (s : Finset V) (v : V) :
    koszulMultidegreeIndicator s v = if v ∈ s then 1 else 0 := by
  rw [koszulMultidegreeIndicator_def, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply, eq_comm (b := v)]
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, Finset.sum_eq_single v (fun b _ hbv ↦ ite_eq_right hbv.symm)
      (fun h ↦ absurd hv h), ite_eq_left rfl]
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbv : v = b ↦ hv (hbv.symm ▸ hb)
/-- The total `Finsupp.degree` of `koszulMultidegreeIndicator s` equals `s.card`. -/
@[simp, grind =]
theorem degree_koszulMultidegreeIndicator {V : Type*} (s : Finset V) :
    (koszulMultidegreeIndicator s).degree = s.card := by
  classical rw [koszulMultidegreeIndicator_def, map_sum]; simp
/-- The support of `koszulMultidegreeIndicator s` equals `s`. -/
@[simp, grind =]
theorem support_koszulMultidegreeIndicator {V : Type*} (s : Finset V) :
    (koszulMultidegreeIndicator s).support = s := by
  classical ext v; rw [Finsupp.mem_support_iff, koszulMultidegreeIndicator_apply]
  split_ifs with hv <;> simp [hv]
/-- Inserting `v ∉ s` adds `Finsupp.single v 1` to `koszulMultidegreeIndicator s`. -/
theorem koszulMultidegreeIndicator_insert {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∉ s) : koszulMultidegreeIndicator (insert v s) =
      Finsupp.single v 1 + koszulMultidegreeIndicator s := by
  rw [koszulMultidegreeIndicator_def, Finset.sum_insert hv, ← koszulMultidegreeIndicator_def]
/-- `koszulMultidegreeIndicator s ≤ α` holds iff `s ⊆ α.support`. -/
theorem koszulMultidegreeIndicator_le_iff {V : Type*} {s : Finset V} {α : V →₀ ℕ} :
    koszulMultidegreeIndicator s ≤ α ↔ s ⊆ α.support := by
  classical
  rw [Finsupp.le_def]; refine ⟨fun h v hv ↦ Finsupp.mem_support_iff.mpr ?_, fun h v ↦ ?_⟩
  · have hv1 := h v; rw [koszulMultidegreeIndicator_apply, ite_eq_left hv] at hv1; omega
  · rw [koszulMultidegreeIndicator_apply]; split_ifs with hv
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h hv))
    · exact Nat.zero_le _
end SignsAndIndicators

/-! ### 2. Homological comparison, product homology, and short-exact shift helpers -/

section HomologicalHelpers
universe u
/-- Canonical equivalence `(LinearMap.ker (0 : A →ₗ[k] B) ⧸ S.comap subtype) ≃ₗ[k] A ⧸ S`. -/
noncomputable def kerZeroQuotientEquiv {k : Type u} [CommRing k] {A B : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (S : Submodule k A) :
    (LinearMap.ker (0 : A →ₗ[k] B) ⧸ S.comap (LinearMap.ker (0 : A →ₗ[k] B)).subtype) ≃ₗ[k]
      (A ⧸ S) :=
  Submodule.Quotient.equiv _ S
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, LinearMap.mem_ker.mpr rfl⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } <| by
    ext a; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨y, hy, hya⟩ ↦ hya ▸ hy, fun ha ↦ ⟨⟨a, LinearMap.mem_ker.mpr rfl⟩, ha, rfl⟩⟩
/-- Canonical `k`-linear homology equivalence induced by compatible equivalences `eU` and `eX`
between `(U₁ → X₁ → Y₁)` and `(U₂ → X₂ → Y₂)` preserving kernels. -/
noncomputable def homologyEquivOfChainEquiv {k : Type u} [CommRing k] {U₁ X₁ Y₁ U₂ X₂ Y₂ : Type u}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup X₁] [Module k X₁] [AddCommGroup Y₁] [Module k Y₁]
    [AddCommGroup U₂] [Module k U₂] [AddCommGroup X₂] [Module k X₂] [AddCommGroup Y₂] [Module k Y₂]
    (f₁ : U₁ →ₗ[k] X₁) (g₁ : X₁ →ₗ[k] Y₁) (f₂ : U₂ →ₗ[k] X₂) (g₂ : X₂ →ₗ[k] Y₂)
    (eU : U₁ ≃ₗ[k] U₂) (eX : X₁ ≃ₗ[k] X₂) (hf : f₂.comp eU.toLinearMap = eX.toLinearMap.comp f₁)
    (hker : ∀ x : X₁, g₂ (eX x) = 0 ↔ g₁ x = 0) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype) ≃ₗ[k]
      (LinearMap.ker g₂ ⧸ (LinearMap.range f₂).comap (LinearMap.ker g₂).subtype) := by
  let eK : LinearMap.ker g₁ ≃ₗ[k] LinearMap.ker g₂ :=
    { toFun := fun x ↦ ⟨eX x.1, LinearMap.mem_ker.mpr ((hker x.1).mpr (LinearMap.mem_ker.mp x.2))⟩
      invFun := fun y ↦ ⟨eX.symm y.1, LinearMap.mem_ker.mpr <|
        (hker (eX.symm y.1)).mp ((congrArg g₂ (eX.apply_symm_apply y.1)).trans
          (LinearMap.mem_ker.mp y.2))⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eX.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eX _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX _ _) }
  exact Submodule.Quotient.equiv _ _ eK <| by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      eK, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun ⟨⟨x, _⟩, ⟨u₁, hx⟩, hxy⟩ ↦ ⟨eU u₁, ?_⟩, fun ⟨u₂, hu₂⟩ ↦ ?_⟩
    · have h := LinearMap.congr_fun hf u₁
      have hxy' : eX x = y := Subtype.mk.inj hxy
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [h, show f₁ u₁ = x from hx, hxy']
    · refine ⟨⟨eX.symm y, LinearMap.mem_ker.mpr <| (hker (eX.symm y)).mp
          ((congrArg g₂ (eX.apply_symm_apply y)).trans (LinearMap.mem_ker.mp hy))⟩,
        ⟨eU.symm u₂, eX.injective <| by
          have h := LinearMap.congr_fun hf (eU.symm u₂)
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
          rw [← h, eU.apply_symm_apply, eX.apply_symm_apply, hu₂]⟩,
        Subtype.ext (eX.apply_symm_apply y)⟩
/-- Direct `k`-linear homology isomorphism between a 3-term sequence `(U₁ → X₁ → Y₁)` and a
product of 3-term sequences `∀ r, (U₂ r → X₂ r → Y₂ r)`. -/
noncomputable def homologyEquivPi {k : Type u} [CommRing k] {I : Type u}
    {U₁ X₁ Y₁ : Type u} {U₂ X₂ Y₂ : I → Type u}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup X₁] [Module k X₁] [AddCommGroup Y₁] [Module k Y₁]
    [∀ r, AddCommGroup (U₂ r)] [∀ r, Module k (U₂ r)]
    [∀ r, AddCommGroup (X₂ r)] [∀ r, Module k (X₂ r)]
    [∀ r, AddCommGroup (Y₂ r)] [∀ r, Module k (Y₂ r)]
    (f₁ : U₁ →ₗ[k] X₁) (g₁ : X₁ →ₗ[k] Y₁)
    (f₂ : ∀ r, U₂ r →ₗ[k] X₂ r) (g₂ : ∀ r, X₂ r →ₗ[k] Y₂ r)
    (eU : U₁ ≃ₗ[k] ∀ r, U₂ r) (eX : X₁ ≃ₗ[k] ∀ r, X₂ r)
    (hf : ∀ u r, f₂ r (eU u r) = eX (f₁ u) r)
    (hker : ∀ x, (∀ r, g₂ r (eX x r) = 0) ↔ g₁ x = 0) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype) ≃ₗ[k]
      ∀ r, LinearMap.ker (g₂ r) ⧸
        (LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype := by
  let projKer (r : I) : LinearMap.ker g₁ →ₗ[k] LinearMap.ker (g₂ r) :=
    { toFun := fun x ↦ ⟨eX x.1 r,
        LinearMap.mem_ker.mpr ((hker x.1).mpr (LinearMap.mem_ker.mp x.2) r)⟩
      map_add' := fun a b ↦ Subtype.ext (congrFun (map_add eX a.1 b.1) r)
      map_smul' := fun c a ↦ Subtype.ext (congrFun (map_smul eX c a.1) r) }
  let π : LinearMap.ker g₁ →ₗ[k]
      ∀ r, (LinearMap.ker (g₂ r) ⧸ (LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype) :=
    LinearMap.pi fun r ↦ ((LinearMap.range (f₂ r)).comap (LinearMap.ker (g₂ r)).subtype).mkQ.comp
      (projKer r)
  have hsurj : Function.Surjective π := fun q ↦ by
    choose z hz using fun r ↦ Submodule.Quotient.mk_surjective _ (q r)
    refine ⟨⟨eX.symm (fun r ↦ (z r).1), LinearMap.mem_ker.mpr <| (hker _).mp fun r ↦ by
      rw [eX.apply_symm_apply]; exact LinearMap.mem_ker.mp (z r).2⟩, funext fun r ↦ ?_⟩
    dsimp only [π, projKer, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hz r]; congr 1; exact Subtype.ext (congrFun (eX.apply_symm_apply _) r)
  have hkerπ : LinearMap.ker π = (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype := by
    ext ⟨x, hx⟩
    simp only [π, projKer, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.comp_apply,
      Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ r ↦ ⟨eU u r, by rw [hf u r, hu]⟩⟩
    choose w hw using h
    refine ⟨eU.symm w, eX.injective (funext fun r ↦ ?_)⟩
    rw [← hf (eU.symm w) r, eU.apply_symm_apply, hw r]
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k _)
    (by rw [hkerπ, LinearEquiv.refl_toLinearMap, Submodule.map_id])).trans
    (π.quotKerEquivOfSurjective hsurj)
private noncomputable def shortExactHomologyZeroEquiv {k : Type u} [CommRing k]
    {A₀ B₁ B₀ C₁ C₀ : Type u} [AddCommGroup A₀] [Module k A₀] [AddCommGroup B₁] [Module k B₁]
    [AddCommGroup B₀] [Module k B₀] [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₀] [Module k C₀]
    (dB₀ : B₁ →ₗ[k] B₀) (dC₀ : C₁ →ₗ[k] C₀) (f₀ : A₀ →ₗ[k] B₀) (g₁ : B₁ →ₗ[k] C₁)
    (g₀ : B₀ →ₗ[k] C₀) (hg₁ : Function.Surjective g₁) (hg₀ : Function.Surjective g₀)
    (hex₀ : Function.Exact f₀ g₀) (hcomm₀ : dC₀.comp g₁ = g₀.comp dB₀)
    (hmin : LinearMap.range f₀ ≤ LinearMap.range dB₀) :
    (B₀ ⧸ LinearMap.range dB₀) ≃ₗ[k] (C₀ ⧸ LinearMap.range dC₀) := by
  let π : B₀ →ₗ[k] (C₀ ⧸ LinearMap.range dC₀) := (LinearMap.range dC₀).mkQ.comp g₀
  have hker : LinearMap.ker π = LinearMap.range dB₀ := by
    refine le_antisymm (fun b hb ↦ ?_) (by
      rintro _ ⟨b₁, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← LinearMap.comp_apply, ← hcomm₀]; exact ⟨g₁ b₁, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hb
    obtain ⟨c₁, hc₁⟩ := hb; obtain ⟨b₁, rfl⟩ := hg₁ c₁
    obtain ⟨a₀, ha₀⟩ := (hex₀ _).mp (show g₀ (b - dB₀ b₁) = 0 by
      rw [map_sub, ← LinearMap.comp_apply, ← hcomm₀, LinearMap.comp_apply, hc₁, sub_self])
    exact (show b = dB₀ b₁ + f₀ a₀ by rw [ha₀]; abel) ▸
      Submodule.add_mem _ ⟨b₁, rfl⟩ (hmin ⟨a₀, rfl⟩)
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k _)
    (by rw [hker, LinearEquiv.refl_toLinearMap, Submodule.map_id])).trans
    (π.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hg₀))
private noncomputable def shortExactHomologyShiftEquiv {k : Type u} [CommRing k]
    {A₂ A₁ Y_A B₃ B₂ B₁ Y_B C₃ C₂ C₁ : Type u} [AddCommGroup A₂] [Module k A₂]
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup Y_A] [Module k Y_A]
    [AddCommGroup B₃] [Module k B₃] [AddCommGroup B₂] [Module k B₂]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup Y_B] [Module k Y_B]
    [AddCommGroup C₃] [Module k C₃] [AddCommGroup C₂] [Module k C₂] [AddCommGroup C₁] [Module k C₁]
    (dA₁ : A₂ →ₗ[k] A₁) (outA : A₁ →ₗ[k] Y_A) (dB₂ : B₃ →ₗ[k] B₂) (dB₁ : B₂ →ₗ[k] B₁)
    (outB : B₁ →ₗ[k] Y_B) (dC₂ : C₃ →ₗ[k] C₂) (dC₁ : C₂ →ₗ[k] C₁)
    (f₂ : A₂ →ₗ[k] B₂) (f₁ : A₁ →ₗ[k] B₁) (fY : Y_A →ₗ[k] Y_B)
    (g₃ : B₃ →ₗ[k] C₃) (g₂ : B₂ →ₗ[k] C₂) (g₁ : B₁ →ₗ[k] C₁)
    (hf₁ : Function.Injective f₁) (hfY : Function.Injective fY)
    (hg₃ : Function.Surjective g₃) (hg₂ : Function.Surjective g₂)
    (hex₂ : Function.Exact f₂ g₂) (hex₁ : Function.Exact f₁ g₁)
    (hfcomm₁ : dB₁.comp f₂ = f₁.comp dA₁) (hfcommY : outB.comp f₁ = fY.comp outA)
    (hgcomm₂ : dC₂.comp g₃ = g₂.comp dB₂) (hgcomm₁ : dC₁.comp g₂ = g₁.comp dB₁)
    (hdB_comp₁ : dB₁.comp dB₂ = 0) (hdB_compY : outB.comp dB₁ = 0)
    (hBex₂ : LinearMap.ker dB₁ ≤ LinearMap.range dB₂)
    (hliftA : ∀ a₁ ∈ LinearMap.ker outA, f₁ a₁ ∈ LinearMap.range dB₁) :
    (LinearMap.ker dC₁ ⧸ (LinearMap.range dC₂).comap (LinearMap.ker dC₁).subtype) ≃ₗ[k]
      (LinearMap.ker outA ⧸ (LinearMap.range dA₁).comap (LinearMap.ker outA).subtype) := by
  let E : Submodule k B₂ := LinearMap.ker (g₁.comp dB₁)
  let toKerC : E →ₗ[k] LinearMap.ker dC₁ :=
    { toFun := fun x ↦ ⟨g₂ x.1, LinearMap.mem_ker.mpr <| by
        rw [← LinearMap.comp_apply, hgcomm₁]; exact LinearMap.mem_ker.mp x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add g₂ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul g₂ r x.1) }
  let pL : E →ₗ[k] LinearMap.ker dC₁ ⧸ (LinearMap.range dC₂).comap (LinearMap.ker dC₁).subtype :=
    ((LinearMap.range dC₂).comap (LinearMap.ker dC₁).subtype).mkQ.comp toKerC
  have hpL_surj : Function.Surjective pL := fun q ↦ by
    obtain ⟨⟨c₂, hc₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨b₂, rfl⟩ := hg₂ c₂
    exact ⟨⟨b₂, LinearMap.mem_ker.mpr <| by
      rw [← hgcomm₁, LinearMap.comp_apply]; exact LinearMap.mem_ker.mp hc₂⟩, rfl⟩
  let f₁Equiv : A₁ ≃ₗ[k] LinearMap.range f₁ := LinearEquiv.ofInjective f₁ hf₁
  let toRangeF : E →ₗ[k] LinearMap.range f₁ :=
    { toFun := fun x ↦ ⟨dB₁ x.1, (hex₁ _).mp (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add dB₁ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul dB₁ r x.1) }
  let toKerA : E →ₗ[k] LinearMap.ker outA :=
    { toFun := fun x ↦ ⟨f₁Equiv.symm (toRangeF x), LinearMap.mem_ker.mpr <| hfY <| by
        have hval : f₁ (f₁Equiv.symm (toRangeF x)) = dB₁ x.1 :=
          congrArg Subtype.val (f₁Equiv.apply_symm_apply _)
        rw [map_zero, ← LinearMap.comp_apply, ← hfcommY, LinearMap.comp_apply, hval,
          ← LinearMap.comp_apply, hdB_compY, LinearMap.zero_apply]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (f₁Equiv.symm.toLinearMap.comp toRangeF) x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (f₁Equiv.symm.toLinearMap.comp toRangeF) r x) }
  let pR : E →ₗ[k] LinearMap.ker outA ⧸ (LinearMap.range dA₁).comap (LinearMap.ker outA).subtype :=
    ((LinearMap.range dA₁).comap (LinearMap.ker outA).subtype).mkQ.comp toKerA
  have hpR_surj : Function.Surjective pR := fun q ↦ by
    obtain ⟨⟨a₁, ha₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b₂, hb₂⟩ := hliftA a₁ ha₁
    have hb₂E : b₂ ∈ E := LinearMap.mem_ker.mpr <| by
      rw [LinearMap.comp_apply, hb₂]; exact (hex₁ _).mpr ⟨a₁, rfl⟩
    refine ⟨⟨b₂, hb₂E⟩, ?_⟩
    change Submodule.Quotient.mk (toKerA ⟨b₂, hb₂E⟩) = Submodule.Quotient.mk ⟨a₁, ha₁⟩
    congr 1; apply Subtype.ext; apply f₁Equiv.injective
    exact (f₁Equiv.apply_symm_apply _).trans (Subtype.ext hb₂)
  have hker_eq : LinearMap.ker pL = LinearMap.ker pR := by
    ext ⟨b₂, hb₂⟩
    simp only [pL, pR, toKerC, toKerA, toRangeF, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun ⟨c₃, hc₃⟩ ↦ ?_, fun ⟨a₂, ha₂⟩ ↦ ?_⟩
    · obtain ⟨b₃, rfl⟩ := hg₃ c₃
      obtain ⟨a₂, ha₂⟩ := (hex₂ _).mp (show g₂ (b₂ - dB₂ b₃) = 0 by
        rw [map_sub, ← LinearMap.comp_apply, ← hgcomm₂, LinearMap.comp_apply, hc₃, sub_self])
      refine ⟨a₂, f₁Equiv.injective ((f₁Equiv.apply_symm_apply _).symm ▸ Subtype.ext ?_)⟩
      change f₁ (dA₁ a₂) = dB₁ b₂
      rw [← LinearMap.comp_apply, ← hfcomm₁, LinearMap.comp_apply, ha₂, map_sub,
        ← LinearMap.comp_apply, hdB_comp₁, LinearMap.zero_apply, sub_zero]
    · have hval := congrArg Subtype.val ((congrArg f₁Equiv ha₂).trans (f₁Equiv.apply_symm_apply _))
      change f₁ (dA₁ a₂) = dB₁ b₂ at hval
      have hdB₁_eq : dB₁ (b₂ - f₂ a₂) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hfcomm₁, LinearMap.comp_apply, hval, sub_self]
      obtain ⟨b₃, hb₃⟩ := hBex₂ (LinearMap.mem_ker.mpr hdB₁_eq)
      exact ⟨g₃ b₃, by rw [← LinearMap.comp_apply, hgcomm₂, LinearMap.comp_apply, hb₃, map_sub,
        (hex₂ _).mpr ⟨a₂, rfl⟩, sub_zero]⟩
  exact (pL.quotKerEquivOfSurjective hpL_surj).symm.trans
    ((Submodule.Quotient.equiv _ _ (LinearEquiv.refl k E)
      (by rw [hker_eq, LinearEquiv.refl_toLinearMap, Submodule.map_id])).trans
      (pR.quotKerEquivOfSurjective hpR_surj))
private theorem sum_offDiag_cancel {k : Type*} [AddCommGroup k] {α : Type*} [LinearOrder α]
    (S : Finset α) (F : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → k)
    (hc : ∀ u (hu : u ∈ S) v (hv : v ∈ S) (huv : u < v),
      F u hu v hv huv.ne + F v hv u hu huv.ne' = 0) :
    ∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm = 0 := by
  let G (u v : α) : k :=
    if hu : u ∈ S then if hv : v ∈ S then if hne : u ≠ v then F u hu v hv hne else 0 else 0 else 0
  have hG : (∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm) =
      ∑ p ∈ S ×ˢ S, G p.1 p.2 := by
    rw [Finset.sum_product]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach S fun u ↦ ∑ v ∈ S, G u v)
    rw [← Finset.add_sum_erase S _ u.2, show G u.1 u.1 = 0 by simp [G], zero_add,
      ← Finset.sum_attach (S.erase u.1) (G u.1)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp [G, u.2, Finset.mem_of_mem_erase v.2, (Finset.ne_of_mem_erase v.2).symm]
  let P₁ := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let P₂ := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  let P₀ := (S ×ˢ S).filter fun p ↦ p.1 = p.2
  have hunion : S ×ˢ S = (P₁ ∪ P₂) ∪ P₀ := by
    ext ⟨u, v⟩; simp only [P₁, P₂, P₀, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm ↦ (lt_trichotomy u v).elim (fun h ↦ Or.inl (Or.inl ⟨hm, h⟩))
        (fun h ↦ h.elim (fun he ↦ Or.inr ⟨hm, he⟩) fun hg ↦ Or.inl (Or.inr ⟨hm, hg⟩)),
      fun h ↦ h.elim (fun h12 ↦ h12.elim And.left And.left) And.left⟩
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2).false
  have hd0 : Disjoint (P₁ ∪ P₂) P₀ := Finset.disjoint_left.mpr fun p h12 h0 ↦
    (Finset.mem_union.mp h12).elim
      (fun h1 ↦ ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h1).2).false)
      (fun h2 ↦ ((Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp h2).2).false)
  rw [hG, hunion, Finset.sum_union hd0,
    Finset.sum_eq_zero (s := P₀) (fun p hp ↦ by simp [G, (Finset.mem_filter.mp hp).2]),
    add_zero, Finset.sum_union hd12]
  have hswap : ∑ p ∈ P₂, G p.1 p.2 = ∑ p ∈ P₁, G p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).symm,
          (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).symm,
          (Finset.mem_filter.mp hq).2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp; obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
  dsimp only [G]
  rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left hlt.ne, dite_eq_left hv, dite_eq_left hu,
    dite_eq_left hlt.ne']
  exact hc p.1 hu p.2 hv hlt
end HomologicalHelpers

/-! ### 3. Finite-subset Koszul complexes and contracting-homotopy acyclicity -/

section SubsetKoszulComplex
universe u
variable {V : Type u} [LinearOrder V]
/-- Index type `{t : Set.powersetCard V i // t.val ⊆ W ∧ Q t.val}` for the degree-`i` term of a
finite-subset Koszul complex supported in `W : Finset V` with subset predicate `Q`. -/
abbrev KoszulSubsetIdx (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  {t : Set.powersetCard V i // t.val ⊆ W ∧ Q t.val}
/-- Inserts `v ∈ W \ t` into `t : KoszulSubsetIdx W Q i` when `Q` is upward closed on `W`. -/
def koszulSubsetInsert {W : Finset V} {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {i : ℕ} (t : KoszulSubsetIdx W Q i) {v : V} (hvW : v ∈ W) (hvt : v ∉ t.1.val) :
    KoszulSubsetIdx W Q (i + 1) :=
  ⟨⟨insert v t.1.val, by
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hvt, t.1.prop]⟩,
    Finset.insert_subset hvW t.2.1,
    hQ (Finset.subset_insert _ _) (Finset.insert_subset hvW t.2.1) t.2.2⟩
/-- Erases `v₀ ∈ s` from `s : KoszulSubsetIdx W Q (i + 1)` when `v₀` reflects `Q`. -/
def koszulSubsetErase {W : Finset V} {Q : Finset V → Prop} {v₀ : V}
    (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∈ s.1.val) :
    KoszulSubsetIdx W Q i :=
  ⟨⟨s.1.val.erase v₀, by
      rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hv₀, s.1.prop, Nat.add_sub_cancel]⟩,
    (Finset.erase_subset v₀ s.1.val).trans s.2.1,
    hv₀Q ((Finset.erase_subset v₀ s.1.val).trans s.2.1) (Finset.insert_erase hv₀ ▸ s.2.2)⟩
/-- Degree-`i` chain `k`-module `KoszulSubsetIdx W Q i → k` of a finite-subset Koszul complex. -/
abbrev KoszulSubsetChain (k : Type u) (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  KoszulSubsetIdx W Q i → k
/-- Outgoing index type for `KoszulSubsetChain`: `PEmpty` at `0` and `KoszulSubsetIdx W Q i` at
`i + 1`. -/
def KoszulSubsetPrevIdx (W : Finset V) (Q : Finset V → Prop) : ℕ → Type u
  | 0 => PEmpty.{u + 1} | i + 1 => KoszulSubsetIdx W Q i
/-- Target module family for outgoing subset Koszul boundaries. -/
abbrev KoszulSubsetPrevChain (k : Type u) (W : Finset V) (Q : Finset V → Prop) (i : ℕ) : Type u :=
  KoszulSubsetPrevIdx W Q i → k
/-- Alternating deletion/insertion differential on `KoszulSubsetChain k W Q` when `Q` is upward
closed on subsets of `W`. -/
def koszulSubsetBoundary (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) :
    KoszulSubsetChain k W Q (i + 1) →ₗ[k] KoszulSubsetChain k W Q i where
  toFun g t := ∑ v ∈ (W.filter (· ∉ t.1.val)).attach, koszulFinsetSign k t.1.val v.1 *
    g (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp v.2).2)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise evaluation formula for `MvPolynomial.koszulSubsetBoundary`. -/
@[simp, grind =]
theorem koszulSubsetBoundary_apply (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ)
    (g : KoszulSubsetChain k W Q (i + 1)) (t : KoszulSubsetIdx W Q i) :
    koszulSubsetBoundary k W hQ i g t = ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
      koszulFinsetSign k t.1.val v.1 *
        g (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1 (Finset.mem_filter.mp v.2).2) := rfl
/-- Successive differentials of `KoszulSubsetChain` compose to zero. -/
@[simp, grind =]
theorem koszulSubsetBoundary_comp_eq_zero (k : Type u) [CommRing k] (W : Finset V)
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) :
    (koszulSubsetBoundary k W hQ i).comp (koszulSubsetBoundary k W hQ (i + 1)) = 0 := by
  refine LinearMap.ext fun g ↦ funext fun t ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, koszulSubsetBoundary_apply]
  let S := W.filter (· ∉ t.1.val)
  have hinner : ∀ u : {u // u ∈ S},
      (W.filter (· ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp u.2).1
        (Finset.mem_filter.mp u.2).2).1.val)) = S.erase u.1 := fun u ↦ by
    ext v; simp only [koszulSubsetInsert, S, Finset.mem_filter, Finset.mem_insert, not_or,
      Finset.mem_erase]; tauto
  let F (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (hne : u ≠ v) : k :=
    (koszulFinsetSign k t.1.val u * koszulFinsetSign k (insert u t.1.val) v) *
      g (koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).1
        (fun hm : v ∈ insert u t.1.val ↦
          (Finset.mem_insert.mp hm).elim hne.symm (Finset.mem_filter.mp hv).2))
  trans ∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_bij (fun v _ ↦ ⟨v.1, hinner u ▸ v.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun w _ ↦ ⟨⟨w.1, (hinner u).symm ▸ w.2⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ by dsimp only [koszulSubsetInsert, F]; rw [mul_assoc])
  · refine sum_offDiag_cancel S F fun u hu v hv huv ↦ ?_; dsimp only [F]
    have hins : koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).1
        (fun hm : v ∈ insert u t.1.val ↦
          (Finset.mem_insert.mp hm).elim huv.ne' (Finset.mem_filter.mp hv).2) =
      koszulSubsetInsert hQ
        (koszulSubsetInsert hQ t (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
        (Finset.mem_filter.mp hu).1
        (fun hm : u ∈ insert v t.1.val ↦
          (Finset.mem_insert.mp hm).elim huv.ne (Finset.mem_filter.mp hu).2) :=
      Subtype.ext (Subtype.ext (Finset.insert_comm v u t.1.val))
    rw [hins, koszulFinsetSign_swap_neg k (Finset.mem_filter.mp hu).2 huv, neg_mul, neg_add_cancel]
/-- Outgoing boundary of `KoszulSubsetChain k W Q`: `0` in degree `0` and
`koszulSubsetBoundary k W hQ i` in degree `i + 1`. -/
def koszulSubsetOutBoundary (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) :
    (i : ℕ) → KoszulSubsetChain k W Q i →ₗ[k] KoszulSubsetPrevChain k W Q i
  | 0 => 0 | i + 1 => koszulSubsetBoundary k W hQ i
/-- Homology `k`-modules of the finite-subset Koszul complex `(KoszulSubsetChain k W Q, ∂)`. -/
abbrev KoszulSubsetHomology (k : Type u) [CommRing k] (W : Finset V) {Q : Finset V → Prop}
    (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂) (i : ℕ) : Type u :=
  LinearMap.ker (koszulSubsetOutBoundary k W hQ i) ⧸
    (LinearMap.range (koszulSubsetBoundary k W hQ i)).comap
      (LinearMap.ker (koszulSubsetOutBoundary k W hQ i)).subtype
private def koszulSubsetHomotopy (k : Type u) [CommRing k] {W : Finset V} {Q : Finset V → Prop}
    {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s) (i : ℕ) :
    KoszulSubsetChain k W Q i →ₗ[k] KoszulSubsetChain k W Q (i + 1) where
  toFun f s := if hv₀ : v₀ ∈ s.1.val then
    koszulFinsetSign k (s.1.val.erase v₀) v₀ * f (koszulSubsetErase hv₀Q s hv₀) else 0
  map_add' _ _ := funext fun _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
private theorem koszulSubsetHomotopy_apply_of_mem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (f : KoszulSubsetChain k W Q i) (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∈ s.1.val) :
    koszulSubsetHomotopy k hv₀Q i f s =
      koszulFinsetSign k (s.1.val.erase v₀) v₀ * f (koszulSubsetErase hv₀Q s hv₀) := by
  simp only [koszulSubsetHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hv₀, ↓reduceDIte]
private theorem koszulSubsetHomotopy_apply_of_notMem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} {v₀ : V} (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    {i : ℕ} (f : KoszulSubsetChain k W Q i) (s : KoszulSubsetIdx W Q (i + 1)) (hv₀ : v₀ ∉ s.1.val) :
    koszulSubsetHomotopy k hv₀Q i f s = 0 := by
  simp only [koszulSubsetHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hv₀, ↓reduceDIte]
private theorem koszulSubsetBoundary_zero_homotopy (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    (f : KoszulSubsetChain k W Q 0) :
    koszulSubsetBoundary k W hQ 0 (koszulSubsetHomotopy k hv₀Q 0 f) = f := by
  funext t
  have ht0 : t.1.val = ∅ := Finset.card_eq_zero.mp t.1.prop
  have hv₀mem : v₀ ∈ W.filter (· ∉ t.1.val) := by simp [ht0, hv₀W]
  rw [koszulSubsetBoundary_apply, Finset.sum_eq_single ⟨v₀, hv₀mem⟩]
  · have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t hv₀W (Finset.mem_filter.mp hv₀mem).2).1.val :=
      Finset.mem_insert_self v₀ t.1.val
    rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
    have her : (insert v₀ t.1.val).erase v₀ = t.1.val :=
      Finset.erase_insert (Finset.mem_filter.mp hv₀mem).2
    have hidx : koszulSubsetErase hv₀Q
        (koszulSubsetInsert hQ t hv₀W (Finset.mem_filter.mp hv₀mem).2) hv₀ins = t :=
      Subtype.ext (Subtype.ext her)
    change koszulFinsetSign k t.1.val v₀ *
      (koszulFinsetSign k ((insert v₀ t.1.val).erase v₀) v₀ * f _) = f t
    rw [hidx, her, ← mul_assoc, koszulFinsetSign_mul_self, one_mul]
  · intro v _ hne
    have hvnot : v₀ ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
        (Finset.mem_filter.mp v.2).2).1.val := fun hm : v₀ ∈ insert v.1 t.1.val ↦
      (Finset.mem_insert.mp hm).elim (fun h ↦ hne (Subtype.ext h.symm))
        (fun h ↦ Finset.notMem_empty v₀ (ht0 ▸ h))
    rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q f _ hvnot, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_attach _ _) h
private theorem koszulSubsetBoundary_succ_homotopy (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s)
    (q : ℕ) (f : KoszulSubsetChain k W Q (q + 1)) :
    koszulSubsetBoundary k W hQ (q + 1) (koszulSubsetHomotopy k hv₀Q (q + 1) f) +
      koszulSubsetHomotopy k hv₀Q q (koszulSubsetBoundary k W hQ q f) = f := by
  classical
  funext t
  rw [Pi.add_apply, koszulSubsetBoundary_apply]
  by_cases hv₀t : v₀ ∈ t.1.val
  · rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q _ t hv₀t, koszulSubsetBoundary_apply]
    let t₀ := koszulSubsetErase hv₀Q t hv₀t
    have hv₀not_s₀ : v₀ ∉ t₀.1.val := Finset.notMem_erase v₀ t.1.val
    have ht_eq : insert v₀ t₀.1.val = t.1.val := Finset.insert_erase hv₀t
    have hterm1 : (∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          koszulFinsetSign k t.1.val v.1 *
            koszulSubsetHomotopy k hv₀Q (q + 1) f
              (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
                (Finset.mem_filter.mp v.2).2)) =
        ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          (koszulFinsetSign k (insert v₀ t₀.1.val) v.1 *
              koszulFinsetSign k (insert v.1 t₀.1.val) v₀) *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv_ne : v.1 ≠ v₀ := fun h ↦ (Finset.mem_filter.mp v.2).2 (h ▸ hv₀t)
      have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2).1.val := Finset.mem_insert_of_mem hv₀t
      rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
      have her_eq : (insert v.1 t.1.val).erase v₀ = insert v.1 t₀.1.val :=
        Finset.erase_insert_of_ne hv_ne
      have hidx : koszulSubsetErase hv₀Q (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2) hv₀ins =
          koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h)) :=
        Subtype.ext (Subtype.ext her_eq)
      change koszulFinsetSign k t.1.val v.1 *
        (koszulFinsetSign k ((insert v.1 t.1.val).erase v₀) v₀ * f _) = _
      rw [hidx, her_eq, ht_eq, mul_assoc]
    have hv₀S₀ : v₀ ∈ W.filter (· ∉ t₀.1.val) := Finset.mem_filter.mpr ⟨hv₀W, hv₀not_s₀⟩
    have hterm2 : koszulFinsetSign k (t.1.val.erase v₀) v₀ *
          ∑ v ∈ (W.filter (· ∉ t₀.1.val)).attach, koszulFinsetSign k t₀.1.val v.1 *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (Finset.mem_filter.mp v.2).2) =
        f t + ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
          (koszulFinsetSign k t₀.1.val v₀ * koszulFinsetSign k t₀.1.val v.1) *
            f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
              (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) := by
      change koszulFinsetSign k t₀.1.val v₀ * _ = _
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v₀, hv₀S₀⟩)]
      congr 1
      · have hidx0 : koszulSubsetInsert hQ t₀ hv₀W hv₀not_s₀ = t :=
          Subtype.ext (Subtype.ext ht_eq)
        rw [← mul_assoc, hidx0, koszulFinsetSign_mul_self, one_mul]
      · refine Finset.sum_bij
          (fun v hv ↦ ⟨v.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v.2).1, fun hvt ↦
            (Finset.mem_filter.mp v.2).2 <| Finset.mem_erase.mpr
              ⟨fun hv0 ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext hv0), hvt⟩⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun w _ ↦ ⟨⟨w.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp w.2).1, fun hm ↦
              (Finset.mem_filter.mp w.2).2 (Finset.mem_of_mem_erase hm)⟩⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp w.2).2
              (Subtype.mk.inj h ▸ hv₀t), Finset.mem_attach _ _⟩, rfl⟩)
          fun _ _ ↦ (mul_assoc _ _ _).symm
    rw [hterm1, hterm2, ← add_assoc, add_comm _ (f t), add_assoc, ← Finset.sum_add_distrib]
    suffices h0 : ∑ v ∈ (W.filter (· ∉ t.1.val)).attach,
        ((koszulFinsetSign k (insert v₀ t₀.1.val) v.1 *
            koszulFinsetSign k (insert v.1 t₀.1.val) v₀) *
          f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))) +
          (koszulFinsetSign k t₀.1.val v₀ * koszulFinsetSign k t₀.1.val v.1) *
          f (koszulSubsetInsert hQ t₀ (Finset.mem_filter.mp v.2).1
            (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h)))) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← add_mul, koszulFinsetSign_homotopy_cancel k hv₀not_s₀
      (fun h ↦ (Finset.mem_filter.mp v.2).2 (Finset.mem_of_mem_erase h))
      (fun h ↦ (Finset.mem_filter.mp v.2).2 (h ▸ hv₀t)), zero_mul]
  · rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q _ t hv₀t, add_zero]
    have hv₀mem : v₀ ∈ W.filter (· ∉ t.1.val) := Finset.mem_filter.mpr ⟨hv₀W, hv₀t⟩
    rw [Finset.sum_eq_single ⟨v₀, hv₀mem⟩]
    · have hv₀ins : v₀ ∈ (koszulSubsetInsert hQ t hv₀W hv₀t).1.val :=
        Finset.mem_insert_self v₀ t.1.val
      rw [koszulSubsetHomotopy_apply_of_mem k hv₀Q f _ hv₀ins]
      have her : (insert v₀ t.1.val).erase v₀ = t.1.val := Finset.erase_insert hv₀t
      have hidx : koszulSubsetErase hv₀Q (koszulSubsetInsert hQ t hv₀W hv₀t) hv₀ins = t :=
        Subtype.ext (Subtype.ext her)
      change koszulFinsetSign k t.1.val v₀ *
        (koszulFinsetSign k ((insert v₀ t.1.val).erase v₀) v₀ * f _) = f t
      rw [hidx, her, ← mul_assoc, koszulFinsetSign_mul_self, one_mul]
    · intro v _ hne
      have hv₀not : v₀ ∉ (koszulSubsetInsert hQ t (Finset.mem_filter.mp v.2).1
          (Finset.mem_filter.mp v.2).2).1.val := fun hm : v₀ ∈ insert v.1 t.1.val ↦
        (Finset.mem_insert.mp hm).elim (fun h ↦ hne (Subtype.ext h.symm)) hv₀t
      rw [koszulSubsetHomotopy_apply_of_notMem k hv₀Q f _ hv₀not, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_attach _ _) h
/-- **Contracting-homotopy acyclicity of a finite-subset Koszul complex**: if `v₀ ∈ W` reflects
`Q` under insertion (`Q (insert v₀ s) → Q s`), then every homology module
`KoszulSubsetHomology k W hQ i` is a `Subsingleton`. -/
theorem subsingleton_koszulSubsetHomology_of_mem (k : Type u) [CommRing k] {W : Finset V}
    {Q : Finset V → Prop} (hQ : ∀ ⦃s₁ s₂ : Finset V⦄, s₁ ⊆ s₂ → s₂ ⊆ W → Q s₁ → Q s₂)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀Q : ∀ ⦃s : Finset V⦄, s ⊆ W → Q (insert v₀ s) → Q s) (i : ℕ) :
    Subsingleton (KoszulSubsetHomology k W hQ i) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨fa, hfa⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨fb, hfb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  cases i with
  | zero =>
      exact ⟨koszulSubsetHomotopy k hv₀Q 0 (fa - fb),
        koszulSubsetBoundary_zero_homotopy k hQ hv₀W hv₀Q (fa - fb)⟩
  | succ q =>
      refine ⟨koszulSubsetHomotopy k hv₀Q (q + 1) (fa - fb), ?_⟩
      have hhom := koszulSubsetBoundary_succ_homotopy k hQ hv₀W hv₀Q q (fa - fb)
      have hfa' : koszulSubsetBoundary k W hQ q fa = 0 := LinearMap.mem_ker.mp hfa
      have hfb' : koszulSubsetBoundary k W hQ q fb = 0 := LinearMap.mem_ker.mp hfb
      have hker : koszulSubsetBoundary k W hQ q (fa - fb) = 0 := by
        rw [map_sub, hfa', hfb', sub_self]
      rwa [hker, map_zero, add_zero] at hhom
end SubsetKoszulComplex

/-! ### 4. Internal-degree Koszul chain complex of a graded `MvPolynomial V k`-module -/

section KoszulDegreeComplex
universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
/-- Degree-`i` chain `k`-vector space `Set.powersetCard V i → M.grading.piece (j - i)` of the
internal-degree-`j` Koszul complex of `M : GradedModuleCat (mvPolynomialGrade V k)`. -/
abbrev koszulDegreeChain (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (j : ℤ) (i : ℕ) :
    Type u := Set.powersetCard V i → M.grading.piece (j - (i : ℤ))
/-- Outgoing index type for `koszulDegreeChain`: `PEmpty` at `0` and `Set.powersetCard V i` at
`i + 1`. -/
def KoszulDegreePrevIdx (V : Type u) : ℕ → Type u
  | 0 => PEmpty.{u + 1} | i + 1 => Set.powersetCard V i
/-- Target module family for outgoing degree-`j` Koszul boundaries (definitionally equal to
`koszulDegreeChain M j i` at degree `i + 1`). -/
abbrev koszulDegreePrevChain (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (j : ℤ) (i : ℕ) :
    Type u := KoszulDegreePrevIdx V i → M.grading.piece (j - ((i - 1 : ℕ) : ℤ))
/-- Functorial `k`-linear map on `koszulDegreeChain` induced by a graded morphism `f : M ⟶ N`. -/
def koszulDegreeChainMap {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} (f : M ⟶ N)
    (j : ℤ) (i : ℕ) : koszulDegreeChain M j i →ₗ[k] koszulDegreeChain N j i where
  toFun c t := ⟨f.hom (c t).1, GradedModuleCat.map_mem f (c t).2⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add f.hom _ _)
  map_smul' r _ := funext fun _ ↦ Subtype.ext (LinearMap.map_smul_of_tower f.hom r _)
/-- Coercion of `koszulDegreeChainMap f j i c t` to `N` applies `f.hom` to `(c t).1`. -/
@[simp, grind =]
theorem coe_koszulDegreeChainMap_apply {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M ⟶ N) (j : ℤ) (i : ℕ) (c : koszulDegreeChain M j i) (t : Set.powersetCard V i) :
    (koszulDegreeChainMap f j i c t : N) = f.hom (c t).1 := rfl
private def koszulDegreePrevChainMap {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M ⟶ N) (j : ℤ) : (i : ℕ) → koszulDegreePrevChain M j i →ₗ[k] koszulDegreePrevChain N j i
  | 0 => { toFun := fun _ x ↦ PEmpty.elim x, map_add' := fun _ _ ↦ funext fun x ↦ PEmpty.elim x
           map_smul' := fun _ _ ↦ funext fun x ↦ PEmpty.elim x }
  | i + 1 => koszulDegreeChainMap f j i
/-- Degreewise `k`-linear equivalence on `koszulDegreeChain` induced by an isomorphism `e : M ≅ N`
in `GradedModuleCat`. -/
def koszulDegreeChainEquivOfIso {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} (e : M ≅ N)
    (j : ℤ) (i : ℕ) : koszulDegreeChain M j i ≃ₗ[k] koszulDegreeChain N j i :=
  LinearEquiv.ofLinearMap (koszulDegreeChainMap e.hom j i) (koszulDegreeChainMap e.inv j i)
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext (by change (e.inv ≫ e.hom).hom _ = _; simp))
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext (by change (e.hom ≫ e.inv).hom _ = _; simp))
variable [Fintype V] [LinearOrder V]
/-- Inserts `v ∉ t.val` into `t : Set.powersetCard V i`. -/
def powersetCardInsert {i : ℕ} (t : Set.powersetCard V i) {v : V} (hv : v ∉ t.val) :
    Set.powersetCard V (i + 1) :=
  ⟨insert v t.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hv, t.prop]⟩
/-- Multiplication by `MvPolynomial.X v` as a `k`-linear map between homogeneous pieces of `M`. -/
noncomputable def koszulXSmul (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {p q : ℤ} (hpq : 1 + p = q) (v : V) : M.grading.piece p →ₗ[k] M.grading.piece q where
  toFun m := ⟨(MvPolynomial.X v : MvPolynomial V k) • m.1,
    hpq ▸ SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialGrade_one V k v) m.2⟩
  map_add' m₁ m₂ := Subtype.ext (smul_add _ m₁.1 m₂.1)
  map_smul' r m := Subtype.ext <| by
    change (MvPolynomial.X v : MvPolynomial V k) • (r • m.1) =
      r • ((MvPolynomial.X v : MvPolynomial V k) • m.1)
    rw [← algebraMap_smul (MvPolynomial V k) r, ← algebraMap_smul (MvPolynomial V k) r,
      smul_smul, mul_comm, smul_smul]
/-- Alternating `k`-linear Koszul differential from `koszulDegreeChain M j (i + 1)` to
`koszulDegreeChain M j i`. -/
noncomputable def koszulDegreeBoundary (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (i : ℕ) : koszulDegreeChain M j (i + 1) →ₗ[k] koszulDegreeChain M j i where
  toFun c t := ∑ v ∈ (Finset.univ.filter (· ∉ t.val)).attach,
    koszulFinsetSign k (insert v.1 t.val) v.1 • koszulXSmul M (by push_cast; ring) v.1
      (c (powersetCardInsert t (Finset.mem_filter.mp v.2).2))
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, map_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
/-- Definitional formula for `MvPolynomial.koszulDegreeBoundary`. -/
theorem koszulDegreeBoundary_def (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (i : ℕ) (c : koszulDegreeChain M j (i + 1)) (t : Set.powersetCard V i) :
    (koszulDegreeBoundary M j i c t : M) = ∑ v ∈ (Finset.univ.filter (· ∉ t.val)).attach,
      koszulFinsetSign k t.val v.1 • ((MvPolynomial.X v.1 : MvPolynomial V k) •
        (c (powersetCardInsert t (Finset.mem_filter.mp v.2).2) : M)) := by
  simp only [koszulDegreeBoundary, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
    SetLike.val_smul, koszulFinsetSign_insert_self, koszulXSmul]
/-- Coercion of `koszulDegreeBoundary M j i c t` to `M`. -/
@[simp, grind =]
theorem coe_koszulDegreeBoundary_apply (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (i : ℕ) (c : koszulDegreeChain M j (i + 1)) (t : Set.powersetCard V i) :
    (koszulDegreeBoundary M j i c t : M) = ∑ v ∈ (Finset.univ.filter (· ∉ t.val)).attach,
      koszulFinsetSign k t.val v.1 • ((MvPolynomial.X v.1 : MvPolynomial V k) •
        (c (powersetCardInsert t (Finset.mem_filter.mp v.2).2) : M)) :=
  koszulDegreeBoundary_def M j i c t
/-- Successive differentials of `koszulDegreeChain M j` compose to zero. -/
@[simp, grind =]
theorem koszulDegreeBoundary_comp_eq_zero (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) (i : ℕ) : (koszulDegreeBoundary M j i).comp (koszulDegreeBoundary M j (i + 1)) = 0 := by
  refine LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, Submodule.coe_zero,
    coe_koszulDegreeBoundary_apply]
  let S : Finset V := Finset.univ.filter (· ∉ t.val)
  have hsmul_comm : ∀ (r : k) (u : V) (x : M), (MvPolynomial.X u : MvPolynomial V k) • (r • x) =
      r • ((MvPolynomial.X u : MvPolynomial V k) • x) := fun r u x ↦ by
    rw [← algebraMap_smul (MvPolynomial V k) r, ← algebraMap_smul (MvPolynomial V k) r,
      smul_smul, mul_comm, smul_smul]
  have hinner : ∀ u : {u // u ∈ S},
      (Finset.univ.filter (· ∉ (powersetCardInsert t (Finset.mem_filter.mp u.2).2).val)) =
        S.erase u.1 := fun u ↦ by
    ext v; simp [powersetCardInsert, S, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  let F (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (hne : u ≠ v) : M :=
    (koszulFinsetSign k t.val u * koszulFinsetSign k (insert u t.val) v) •
      ((MvPolynomial.X u : MvPolynomial V k) • ((MvPolynomial.X v : MvPolynomial V k) •
        (c (powersetCardInsert (powersetCardInsert t (Finset.mem_filter.mp hu).2)
          (fun hm : v ∈ insert u t.val ↦
            (Finset.mem_insert.mp hm).elim hne.symm (Finset.mem_filter.mp hv).2)) : M)))
  trans ∑ u ∈ S.attach, ∑ v ∈ (S.erase u.1).attach,
      F u.1 u.2 v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2).symm
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_bij (fun v _ ↦ ⟨v.1, hinner u ▸ v.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun w _ ↦ ⟨⟨w.1, (hinner u).symm ▸ w.2⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ by dsimp only [powersetCardInsert, F]; rw [hsmul_comm, smul_smul])
  · refine sum_offDiag_cancel S F fun u hu v hv huv ↦ ?_; dsimp only [F]
    have hins : powersetCardInsert (powersetCardInsert t (Finset.mem_filter.mp hu).2)
          (fun hm : v ∈ insert u t.val ↦
            (Finset.mem_insert.mp hm).elim huv.ne' (Finset.mem_filter.mp hv).2) =
        powersetCardInsert (powersetCardInsert t (Finset.mem_filter.mp hv).2)
          (fun hm : u ∈ insert v t.val ↦
            (Finset.mem_insert.mp hm).elim huv.ne (Finset.mem_filter.mp hu).2) :=
      Subtype.ext (Finset.insert_comm v u t.val)
    have hcommX : ∀ x : M, (MvPolynomial.X u : MvPolynomial V k) •
        ((MvPolynomial.X v : MvPolynomial V k) • x) =
        (MvPolynomial.X v : MvPolynomial V k) • ((MvPolynomial.X u : MvPolynomial V k) • x) :=
      fun x ↦ by rw [smul_smul, mul_comm, ← smul_smul]
    rw [hins, hcommX, koszulFinsetSign_swap_neg k (Finset.mem_filter.mp hu).2 huv, neg_smul,
      neg_add_cancel]
/-- Outgoing boundary of `koszulDegreeChain M j`: `0` in degree `0` and
`koszulDegreeBoundary M j i` in degree `i + 1`. -/
noncomputable def koszulDegreeOutBoundary (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) : (i : ℕ) → koszulDegreeChain M j i →ₗ[k] koszulDegreePrevChain M j i
  | 0 => 0 | i + 1 => koszulDegreeBoundary M j i
/-- Homology `k`-vector spaces of the internal-degree-`j` Koszul complex of `M`. -/
abbrev koszulDegreeHomology (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (j : ℤ) (i : ℕ) :
    Type u :=
  LinearMap.ker (koszulDegreeOutBoundary M j i) ⧸
    (LinearMap.range (koszulDegreeBoundary M j i)).comap
      (LinearMap.ker (koszulDegreeOutBoundary M j i)).subtype
/-- Canonical `k`-linear equivalence identifying `koszulDegreeHomology M j 0` with the cokernel
`koszulDegreeChain M j 0 ⧸ LinearMap.range (koszulDegreeBoundary M j 0)`. -/
noncomputable def koszulDegreeHomologyZeroEquiv (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (j : ℤ) : koszulDegreeHomology M j 0 ≃ₗ[k]
      (koszulDegreeChain M j 0 ⧸ LinearMap.range (koszulDegreeBoundary M j 0)) :=
  kerZeroQuotientEquiv (LinearMap.range (koszulDegreeBoundary M j 0))
/-- If `M.grading.piece (j - i) = ⊥`, then `koszulDegreeHomology M j i` is a `Subsingleton`. -/
theorem subsingleton_koszulDegreeHomology_of_piece_eq_bot
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} {j : ℤ} {i : ℕ}
    (hbot : M.grading.piece (j - (i : ℤ)) = ⊥) : Subsingleton (koszulDegreeHomology M j i) := by
  have : Subsingleton (M.grading.piece (j - (i : ℤ))) := by rw [hbot]; infer_instance
  infer_instance
/-- `koszulDegreeChainMap f` commutes with `koszulDegreeBoundary`. -/
theorem koszulDegreeBoundary_comp_koszulDegreeChainMap
    {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} (f : M ⟶ N) (j : ℤ) (i : ℕ) :
    (koszulDegreeBoundary N j i).comp (koszulDegreeChainMap f j (i + 1)) =
      (koszulDegreeChainMap f j i).comp (koszulDegreeBoundary M j i) := by
  refine LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, coe_koszulDegreeChainMap_apply, coe_koszulDegreeBoundary_apply,
    map_sum, LinearMap.map_smul_of_tower, map_smul]
private theorem koszulDegreeOutBoundary_comp_koszulDegreeChainMap
    {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} (f : M ⟶ N) (j : ℤ) :
    ∀ i : ℕ, (koszulDegreeOutBoundary N j i).comp (koszulDegreeChainMap f j i) =
      (koszulDegreePrevChainMap f j i).comp (koszulDegreeOutBoundary M j i)
  | 0 => LinearMap.ext fun _ ↦ funext fun x ↦ PEmpty.elim x
  | i + 1 => koszulDegreeBoundary_comp_koszulDegreeChainMap f j i
/-- Canonical `k`-linear equivalence on `koszulDegreeHomology` induced by a graded isomorphism
`e : M ≅ N`. -/
noncomputable def koszulDegreeHomologyEquivOfIso
    {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} (e : M ≅ N) (j : ℤ) (i : ℕ) :
    koszulDegreeHomology M j i ≃ₗ[k] koszulDegreeHomology N j i :=
  homologyEquivOfChainEquiv (koszulDegreeBoundary M j i) (koszulDegreeOutBoundary M j i)
    (koszulDegreeBoundary N j i) (koszulDegreeOutBoundary N j i)
    (koszulDegreeChainEquivOfIso e j (i + 1)) (koszulDegreeChainEquivOfIso e j i)
    (koszulDegreeBoundary_comp_koszulDegreeChainMap e.hom j i) (by
      intro x; cases i with
      | zero => simp [koszulDegreeOutBoundary]
      | succ q =>
          change koszulDegreeBoundary N j q (koszulDegreeChainMap e.hom j (q + 1) x) = 0 ↔
            koszulDegreeBoundary M j q x = 0
          have h1 := LinearMap.congr_fun
            (koszulDegreeBoundary_comp_koszulDegreeChainMap e.hom j q) x
          dsimp only [LinearMap.comp_apply] at h1; rw [h1]
          exact ⟨fun h0 ↦ (koszulDegreeChainEquivOfIso e j q).injective
            ((show koszulDegreeChainEquivOfIso e j q _ = 0 from h0).trans (map_zero _).symm),
            fun h0 ↦ by rw [h0, map_zero]⟩)
end KoszulDegreeComplex

/-! ### 5. Evaluation on `GradedModuleCat.regular` and `GradedModuleCat.free` -/

section FreeEvaluation
universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
private noncomputable abbrev regMod : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
private theorem regular_piece_eq (p : ℤ) :
    (regMod (V := V) (k := k)).grading.piece p = mvPolynomialGrade V k p :=
  congrFun (InternalGrading.ofDecomposition_piece (mvPolynomialGrade V k)) p
private theorem finite_finsupp_degree_eq [Finite V] (m : ℕ) :
    Finite {α : V →₀ ℕ // α.degree = m} :=
  Finite.of_injective (fun α : {α : V →₀ ℕ // α.degree = m} ↦ fun v : V ↦
      (⟨α.1 v, Nat.lt_succ_of_le <| by
        have hle : α.1 v ≤ α.1.degree := by
          change α.1 v ≤ ∑ u ∈ α.1.support, α.1 u; by_cases hv : v ∈ α.1.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
        rwa [α.2] at hle⟩ : Fin (m + 1)))
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v))
variable [Fintype V] [LinearOrder V]
private noncomputable def regularMultidegreeEquiv (m i : ℕ) :
    koszulDegreeChain (regMod (V := V) (k := k)) (m : ℤ) i ≃ₗ[k]
      ∀ α : {α : V →₀ ℕ // α.degree = m}, KoszulSubsetChain k α.1.support (fun _ ↦ True) i := by
  have : Finite {β : V →₀ ℕ // β.degree = m - i} := finite_finsupp_degree_eq (m - i)
  let _ : Fintype {β : V →₀ ℕ // β.degree = m - i} := Fintype.ofFinite _
  refine LinearEquiv.ofLinearMap
    { toFun := fun c α t ↦ (c t.1).1.coeff (α.1 - koszulMultidegreeIndicator t.1.val)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp }
    { toFun := fun g t ↦ if him : i ≤ m then
          ⟨∑ β : {β : V →₀ ℕ // β.degree = m - i}, MvPolynomial.monomial β.1
              (g ⟨β.1 + koszulMultidegreeIndicator t.val, by
                  rw [map_add, β.2, degree_koszulMultidegreeIndicator,
                    Set.powersetCard.mem_iff.mp t.prop, Nat.sub_add_cancel him]⟩
                ⟨t, koszulMultidegreeIndicator_le_iff.mp le_add_self, trivial⟩), by
            rw [regular_piece_eq, show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by omega]
            refine Submodule.sum_mem _ fun β _ ↦ ?_
            have hdeg : (β.1.degree : ℤ) = ((m - i : ℕ) : ℤ) := congrArg Nat.cast β.2
            exact hdeg ▸ monomial_mem_mvPolynomialGrade V k β.1 _⟩ else 0
      map_add' := fun g₁ g₂ ↦ funext fun t ↦ Subtype.ext <| by
        split_ifs with him
        · change (∑ β : {β : V →₀ ℕ // β.degree = m - i}, _) =
            (∑ β : {β : V →₀ ℕ // β.degree = m - i}, _) + ∑ β : {β : V →₀ ℕ // β.degree = m - i}, _
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun β _ ↦ map_add (MvPolynomial.monomial β.1) _ _
        · simp
      map_smul' := fun r g ↦ funext fun t ↦ Subtype.ext <| by
        split_ifs with him
        · change (∑ β : {β : V →₀ ℕ // β.degree = m - i}, _) =
            r • ∑ β : {β : V →₀ ℕ // β.degree = m - i}, _
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ map_smul (MvPolynomial.monomial β.1) r _
        · simp }
    (LinearMap.ext fun g ↦ funext fun α ↦ funext fun t ↦ by
      have him : i ≤ m := calc i = t.1.val.card := (Set.powersetCard.mem_iff.mp t.1.prop).symm
        _ ≤ α.1.support.card := Finset.card_le_card t.2.1
        _ = ∑ _ ∈ α.1.support, 1 := by simp
        _ ≤ ∑ v ∈ α.1.support, α.1 v := Finset.sum_le_sum fun v hv ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        _ = m := α.2
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [dite_eq_left him, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      have hle : koszulMultidegreeIndicator t.1.val ≤ α.1 :=
        koszulMultidegreeIndicator_le_iff.mpr t.2.1
      let β₀ : {β : V →₀ ℕ // β.degree = m - i} := ⟨α.1 - koszulMultidegreeIndicator t.1.val, by
        have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, degree_koszulMultidegreeIndicator, Set.powersetCard.mem_iff.mp t.1.prop,
          α.2] at hd
        omega⟩
      rw [Finset.sum_eq_single β₀]
      · rw [ite_eq_left rfl]
        have hdeg0 : (β₀.1 + koszulMultidegreeIndicator t.1.val).degree = m := by
          rw [map_add, β₀.2, degree_koszulMultidegreeIndicator,
            Set.powersetCard.mem_iff.mp t.1.prop, Nat.sub_add_cancel him]
        have hαeq : (⟨β₀.1 + koszulMultidegreeIndicator t.1.val, hdeg0⟩ :
            {α : V →₀ ℕ // α.degree = m}) = α := Subtype.ext (tsub_add_cancel_of_le hle)
        exact Eq.ndrec (motive := fun α' : {α : V →₀ ℕ // α.degree = m} ↦
          ∀ h : t.1.val ⊆ α'.1.support, g α' ⟨t.1, h, trivial⟩ = g α t)
          (fun _ ↦ congrArg (g α) (Subtype.ext rfl)) hαeq.symm
          (koszulMultidegreeIndicator_le_iff.mp le_add_self)
      · exact fun β _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h)
      · exact fun h ↦ absurd (Finset.mem_univ β₀) h)
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      let p : MvPolynomial V k := (c t).1
      have hmem : p ∈ mvPolynomialGrade V k ((m : ℤ) - (i : ℤ)) :=
        regular_piece_eq (V := V) (k := k) ((m : ℤ) - (i : ℤ)) ▸ (c t).2
      change _ = p
      by_cases him : i ≤ m
      · rw [dite_eq_left him]
        rw [show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by omega, mvPolynomialGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule] at hmem
        ext d; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
        by_cases hd : d.degree = m - i
        · let d₀ : {β : V →₀ ℕ // β.degree = m - i} := ⟨d, hd⟩
          rw [Finset.sum_eq_single d₀]
          · simp only [d₀, ↓reduceIte]; congr 2
            exact add_tsub_cancel_right d (koszulMultidegreeIndicator t.val)
          · exact fun β _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h)
          · exact fun h ↦ absurd (Finset.mem_univ d₀) h
        · rw [Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h : β.1 = d ↦ hd (h ▸ β.2)]
          exact (hmem.coeff_eq_zero (by simpa [Finsupp.weight_apply] using hd)).symm
      · rw [dite_eq_right him, Submodule.coe_zero]
        rw [mvPolynomialGrade_of_neg V k (by omega), Submodule.mem_bot] at hmem; exact hmem.symm)
private theorem regularMultidegreeEquiv_boundary (m i : ℕ)
    (c : koszulDegreeChain (regMod (V := V) (k := k)) (m : ℤ) (i + 1))
    (α : {α : V →₀ ℕ // α.degree = m}) :
    koszulSubsetBoundary k α.1.support (fun _ _ _ _ _ ↦ trivial) i
        (regularMultidegreeEquiv m (i + 1) c α) =
      regularMultidegreeEquiv m i
        (koszulDegreeBoundary (regMod (V := V) (k := k)) (m : ℤ) i c) α := by
  funext t
  dsimp only [regularMultidegreeEquiv, LinearEquiv.ofLinearMap, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, koszulSubsetBoundary_apply]
  rw [coe_koszulDegreeBoundary_apply, MvPolynomial.coeff_sum]
  let γ := α.1 - koszulMultidegreeIndicator t.1.val
  have hsub : α.1.support.filter (· ∉ t.1.val) ⊆ Finset.univ.filter (· ∉ t.1.val) :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  symm
  trans ∑ v ∈ (Finset.univ.filter (· ∉ t.1.val)).attach, if v.1 ∈ α.1.support then
      koszulFinsetSign k t.1.val v.1 *
        (c (powersetCardInsert t.1 (Finset.mem_filter.mp v.2).2)).1.coeff
          (α.1 - koszulMultidegreeIndicator (insert v.1 t.1.val)) else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hvnot : v.1 ∉ t.1.val := (Finset.mem_filter.mp v.2).2
    change (koszulFinsetSign k t.1.val v.1 • (MvPolynomial.X v.1 * (c _).1)).coeff γ = _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hγv : γ v.1 = α.1 v.1 := by
      simp [γ, Finsupp.tsub_apply, koszulMultidegreeIndicator_apply, hvnot]
    by_cases hvα : v.1 ∈ α.1.support
    · have hle1 : Finsupp.single v.1 1 ≤ γ :=
        Finsupp.single_le_iff.mpr (hγv ▸ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvα))
      rw [ite_eq_left hle1, ite_eq_left hvα, one_mul]; congr 2
      rw [koszulMultidegreeIndicator_insert hvnot, add_comm (Finsupp.single v.1 1),
        tsub_add_eq_tsub_tsub]
    · have hnotle : ¬ Finsupp.single v.1 1 ≤ γ := by
        rw [Finsupp.single_le_iff, hγv, Finsupp.notMem_support_iff.mp hvα]; omega
      rw [ite_eq_right hnotle, ite_eq_right hvα, mul_zero]
  · rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun v hv ↦ ⟨v.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp v.2).2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun w _ ↦ ⟨⟨w.1, hsub w.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp w.2).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
private noncomputable def regularMultidegreeHomologyEquiv (m i : ℕ) :
    koszulDegreeHomology (regMod (V := V) (k := k)) (m : ℤ) i ≃ₗ[k]
      ∀ α : {α : V →₀ ℕ // α.degree = m},
        KoszulSubsetHomology k α.1.support (fun _ _ _ _ _ ↦ trivial) i :=
  homologyEquivPi (koszulDegreeBoundary (regMod (V := V) (k := k)) (m : ℤ) i)
    (koszulDegreeOutBoundary (regMod (V := V) (k := k)) (m : ℤ) i)
    (fun α : {α : V →₀ ℕ // α.degree = m} ↦
      koszulSubsetBoundary k α.1.support (fun _ _ _ _ _ ↦ trivial) i)
    (fun α : {α : V →₀ ℕ // α.degree = m} ↦
      koszulSubsetOutBoundary k α.1.support (fun _ _ _ _ _ ↦ trivial) i)
    (regularMultidegreeEquiv m (i + 1)) (regularMultidegreeEquiv m i)
    (regularMultidegreeEquiv_boundary m i) fun x ↦ by
      cases i with
      | zero => simp [koszulDegreeOutBoundary, koszulSubsetOutBoundary]
      | succ q =>
          change (∀ α : {α : V →₀ ℕ // α.degree = m},
              koszulSubsetBoundary k α.1.support (fun _ _ _ _ _ ↦ trivial) q
                (regularMultidegreeEquiv m (q + 1) x α) = 0) ↔
            koszulDegreeBoundary (regMod (V := V) (k := k)) (m : ℤ) q x = 0
          simp_rw [regularMultidegreeEquiv_boundary m q x]
          exact ⟨fun h0 ↦ (regularMultidegreeEquiv m q).injective
            ((funext h0).trans (map_zero _).symm), fun h0 α ↦ by rw [h0, map_zero]; rfl⟩
private theorem subsingleton_koszulDegreeHomology_regular_of_ne
    {q : ℤ} {i : ℕ} (hne : (i, q) ≠ (0, 0)) :
    Subsingleton (koszulDegreeHomology (regMod (V := V) (k := k)) q i) := by
  rcases lt_or_ge q 0 with hneg | hnonneg
  · exact subsingleton_koszulDegreeHomology_of_piece_eq_bot <| by
      rw [regular_piece_eq]; exact mvPolynomialGrade_of_neg V k (by omega)
  · lift q to ℕ using hnonneg; rcases eq_or_ne q 0 with rfl | hq
    · cases i with
      | zero => exact absurd rfl hne
      | succ n => exact subsingleton_koszulDegreeHomology_of_piece_eq_bot <| by
                    rw [regular_piece_eq]; exact mvPolynomialGrade_of_neg V k (by omega)
    · have : ∀ α : {α : V →₀ ℕ // α.degree = q},
          Subsingleton (KoszulSubsetHomology k α.1.support (fun _ _ _ _ _ ↦ trivial) i) :=
        fun α ↦ by
          have hsupp : α.1.support.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
            exact hq (α.2.symm.trans (by simp [hempty]))
          exact subsingleton_koszulSubsetHomology_of_mem k _ hsupp.choose_spec
            (fun _ _ _ ↦ trivial) i
      exact (regularMultidegreeHomologyEquiv (V := V) (k := k) q i).toEquiv.subsingleton
private theorem finrank_koszulDegreeHomology_regular_zero (q : ℤ) :
    Module.finrank k (koszulDegreeHomology (regMod (V := V) (k := k)) q 0) =
      if q = 0 then 1 else 0 := by
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte]
    have huniq_α : ∀ α : {α : V →₀ ℕ // α.degree = 0}, α = ⟨0, rfl⟩ := fun α ↦ Subtype.ext <| by
      ext v; by_cases hv : v ∈ α.1.support
      · exact Finset.sum_eq_zero_iff.mp α.2 v hv
      · exact Finsupp.notMem_support_iff.mp hv
    have hempty_1 : IsEmpty (KoszulSubsetIdx (0 : V →₀ ℕ).support (fun _ ↦ True) 1) := ⟨fun s ↦ by
      have hc := Finset.card_le_card s.2.1
      rw [s.1.prop, Finsupp.support_zero, Finset.card_empty] at hc; omega⟩
    have hrange0 : LinearMap.range
        (koszulSubsetBoundary k (0 : V →₀ ℕ).support (fun _ _ _ _ _ ↦ trivial) 0) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨g, rfl⟩
      rw [Subsingleton.elim g 0, map_zero]; exact Submodule.zero_mem _
    let e0 : KoszulSubsetHomology k (0 : V →₀ ℕ).support (fun _ _ _ _ _ ↦ trivial) 0 ≃ₗ[k] k :=
      (kerZeroQuotientEquiv _).trans <| (Submodule.quotEquivOfEqBot _ hrange0).trans <|
        { toFun := fun f ↦ f ⟨⟨∅, Finset.card_empty⟩, by simp, trivial⟩, invFun := fun r _ ↦ r
          left_inv := fun f ↦ funext fun t ↦ congrArg f (Subtype.ext (Subtype.ext
            (Finset.card_eq_zero.mp t.1.prop).symm))
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ePi : (∀ α : {α : V →₀ ℕ // α.degree = 0},
        KoszulSubsetHomology k α.1.support (fun _ _ _ _ _ ↦ trivial) 0) ≃ₗ[k]
        KoszulSubsetHomology k (0 : V →₀ ℕ).support (fun _ _ _ _ _ ↦ trivial) 0 :=
      { toFun := fun g ↦ g ⟨0, rfl⟩, invFun := fun x α ↦ huniq_α α ▸ x
        left_inv := fun g ↦ funext fun α ↦ by cases huniq_α α; rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eAll : koszulDegreeHomology (regMod (V := V) (k := k)) ((0 : ℕ) : ℤ) 0 ≃ₗ[k] k :=
      (regularMultidegreeHomologyEquiv 0 0).trans (ePi.trans e0)
    exact eAll.finrank_eq.trans (Module.finrank_self k)
  · rw [ite_eq_right hq]
    have : Subsingleton (koszulDegreeHomology (regMod (V := V) (k := k)) q 0) :=
      subsingleton_koszulDegreeHomology_regular_of_ne fun h ↦ hq (Prod.mk.inj h).2
    exact Module.finrank_zero_of_subsingleton
private noncomputable def freeKoszulChainEquiv {I : Type u} [Fintype I] (d : I → ℤ)
    (j : ℤ) (i : ℕ) :
    koszulDegreeChain (GradedModuleCat.free (mvPolynomialGrade V k) d) j i ≃ₗ[k]
      ∀ r : I, koszulDegreeChain (regMod (V := V) (k := k)) (j - d r) i := by
  classical
  refine LinearEquiv.ofLinearMap
    { toFun := fun c r t ↦ ⟨(c t).1 r, by
        rw [regular_piece_eq]
        have hm := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d (j - (i : ℤ))
          (c t).1).mp (c t).2 r
        rwa [show j - (i : ℤ) - d r = j - d r - (i : ℤ) by ring] at hm⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (DFinsupp.add_apply _ _ _)
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext (DFinsupp.smul_apply _ _ _) }
    { toFun := fun g t ↦ ⟨∑ r : I, DirectSum.lof (MvPolynomial V k) I
          (fun _ ↦ MvPolynomial V k) r (g r t).1, by
        rw [GradedModuleCat.mem_free_piece_iff]; intro r
        have hval : (∑ r' : I, DirectSum.lof (MvPolynomial V k) I
            (fun _ ↦ MvPolynomial V k) r' (g r' t).1) r = (g r t).1 := by
          rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single r]
          · simp [DirectSum.lof_eq_of]
          · intro r' _ hne; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
          · exact fun h ↦ absurd (Finset.mem_univ r) h
        rw [hval, show j - (i : ℤ) - d r = j - d r - (i : ℤ) by ring]
        exact regular_piece_eq (V := V) (k := k) (j - d r - (i : ℤ)) ▸ (g r t).2⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ funext fun _ ↦ Subtype.ext <| by
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← algebraMap_smul (MvPolynomial V k) c, map_smul,
          ← algebraMap_smul (MvPolynomial V k) c] }
    (LinearMap.ext fun g ↦ funext fun r ↦ funext fun t ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single r]
      · simp [DirectSum.lof_eq_of]
      · intro r' _ hne; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ r) h)
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| by
      ext r : 1
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single r]
      · simp [DirectSum.lof_eq_of]
      · intro r' _ hne; rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ r) h)
private theorem freeKoszulChainEquiv_boundary {I : Type u} [Fintype I] (d : I → ℤ)
    (j : ℤ) (i : ℕ)
    (c : koszulDegreeChain (GradedModuleCat.free (mvPolynomialGrade V k) d) j (i + 1)) (r : I) :
    koszulDegreeBoundary (regMod (V := V) (k := k)) (j - d r) i
        (freeKoszulChainEquiv d j (i + 1) c r) =
      freeKoszulChainEquiv d j i
        (koszulDegreeBoundary (GradedModuleCat.free (mvPolynomialGrade V k) d) j i c) r := by
  funext t; apply Subtype.ext
  dsimp only [freeKoszulChainEquiv, LinearEquiv.ofLinearMap, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [coe_koszulDegreeBoundary_apply, coe_koszulDegreeBoundary_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← algebraMap_smul (MvPolynomial V k) (koszulFinsetSign k t.val v.1),
    DFinsupp.smul_apply, DFinsupp.smul_apply,
    algebraMap_smul (MvPolynomial V k) (koszulFinsetSign k t.val v.1)]
private theorem nonempty_freeKoszulHomologyEquiv {I : Type u} [Finite I] (d : I → ℤ) (j : ℤ)
    (i : ℕ) : Nonempty (koszulDegreeHomology (GradedModuleCat.free (mvPolynomialGrade V k) d) j i
      ≃ₗ[k] ∀ r : I, koszulDegreeHomology (regMod (V := V) (k := k)) (j - d r) i) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact ⟨homologyEquivPi
    (koszulDegreeBoundary (GradedModuleCat.free (mvPolynomialGrade V k) d) j i)
    (koszulDegreeOutBoundary (GradedModuleCat.free (mvPolynomialGrade V k) d) j i)
    (fun r : I ↦ koszulDegreeBoundary (regMod (V := V) (k := k)) (j - d r) i)
    (fun r : I ↦ koszulDegreeOutBoundary (regMod (V := V) (k := k)) (j - d r) i)
    (freeKoszulChainEquiv d j (i + 1)) (freeKoszulChainEquiv d j i)
    (freeKoszulChainEquiv_boundary d j i) fun x ↦ by
      cases i with
      | zero => simp [koszulDegreeOutBoundary]
      | succ q =>
          change (∀ r : I, koszulDegreeBoundary (regMod (V := V) (k := k)) (j - d r) q
              (freeKoszulChainEquiv d j (q + 1) x r) = 0) ↔
            koszulDegreeBoundary (GradedModuleCat.free (mvPolynomialGrade V k) d) j q x = 0
          simp_rw [freeKoszulChainEquiv_boundary d j q x]
          exact ⟨fun h0 ↦ (freeKoszulChainEquiv d j q).injective
            ((funext h0).trans (map_zero _).symm), fun h0 r ↦ by rw [h0, map_zero]; rfl⟩⟩
/-- Every positive Koszul homology module of a finite graded free `MvPolynomial V k`-module is a
`Subsingleton`. -/
theorem subsingleton_koszulDegreeHomology_free_succ {I : Type u} [Finite I] (d : I → ℤ)
    (j : ℤ) (i : ℕ) : Subsingleton (koszulDegreeHomology
      (GradedModuleCat.free (mvPolynomialGrade V k) d) j (i + 1)) := by
  obtain ⟨e⟩ := nonempty_freeKoszulHomologyEquiv (V := V) (k := k) d j (i + 1)
  have : ∀ r : I, Subsingleton
      (koszulDegreeHomology (regMod (V := V) (k := k)) (j - d r) (i + 1)) :=
    fun r ↦ subsingleton_koszulDegreeHomology_regular_of_ne (by simp)
  exact e.toEquiv.subsingleton
/-- Degree-zero Koszul homology dimension of `GradedModuleCat.free (mvPolynomialGrade V k) d` at
internal degree `j` counts the basis elements of degree `j`. -/
theorem finrank_koszulDegreeHomology_free_zero {I : Type u} [Fintype I] (d : I → ℤ) (j : ℤ) :
    Module.finrank k (koszulDegreeHomology (GradedModuleCat.free (mvPolynomialGrade V k) d) j 0) =
      (Finset.univ.filter fun r : I ↦ d r = j).card := by
  obtain ⟨e⟩ := nonempty_freeKoszulHomologyEquiv (V := V) (k := k) d j 0
  have hfin : ∀ r : I, Module.Finite k
      (koszulDegreeHomology (regMod (V := V) (k := k)) (j - d r) 0) := fun r ↦ by
    by_cases hr : j - d r = 0
    · have hfr := finrank_koszulDegreeHomology_regular_zero (V := V) (k := k) (j - d r)
      rw [ite_eq_left hr] at hfr
      exact Module.finite_of_finrank_pos (hfr.symm ▸ Nat.one_pos)
    · have : Subsingleton (koszulDegreeHomology (regMod (V := V) (k := k)) (j - d r) 0) :=
        subsingleton_koszulDegreeHomology_regular_of_ne fun h ↦ hr (Prod.mk.inj h).2
      infer_instance
  rw [e.finrank_eq, Module.finrank_pi_fintype k]
  simp_rw [finrank_koszulDegreeHomology_regular_zero (V := V) (k := k), sub_eq_zero,
    eq_comm (a := j), Finset.card_filter]
end FreeEvaluation

/-! ### 6. Syzygy dimension-shifting and `polyBetti_eq_finrank_koszulDegreeHomology` -/

section SyzygyAndPolyBetti
universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
private noncomputable def syzygyObj {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) :
    ℕ → GradedModuleCat.{u} (mvPolynomialGrade V k)
  | 0 => M | 1 => GradedModuleCat.kernelObj r.augmentation
  | n + 2 => GradedModuleCat.kernelObj (r.differential n)
private noncomputable def syzygyIn {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) :
    ∀ m : ℕ, syzygyObj r (m + 1) ⟶ r.termObj m
  | 0 => GradedModuleCat.kernelι r.augmentation
  | n + 1 => GradedModuleCat.kernelι (r.differential n)
private noncomputable def syzygyOut {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) :
    ∀ m : ℕ, r.termObj m ⟶ syzygyObj r m
  | 0 => r.augmentation
  | 1 => GradedModuleCat.ofHom
      (LinearMap.codRestrict (LinearMap.ker r.π) (r.d 0) fun x ↦
        LinearMap.mem_ker.mpr ((r.exact_d_π (r.d 0 x)).mpr ⟨x, rfl⟩))
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]; exact (InternalGrading.mem_ker_piece _ _).mpr
          (add_zero p ▸ (r.isHomogeneous_d 0).map_mem hx))
  | n + 2 => GradedModuleCat.ofHom
      (LinearMap.codRestrict (LinearMap.ker (r.d n)) (r.d (n + 1)) fun x ↦
        LinearMap.mem_ker.mpr ((r.exact_d_d n (r.d (n + 1) x)).mpr ⟨x, rfl⟩))
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero]; exact (InternalGrading.mem_ker_piece _ _).mpr
          (add_zero p ▸ (r.isHomogeneous_d (n + 1)).map_mem hx))
private theorem syzygyIn_injective {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) (m : ℕ) :
    Function.Injective (syzygyIn r m).hom := by cases m <;> exact Submodule.subtype_injective _
private theorem syzygyOut_surjective {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) (m : ℕ) :
    Function.Surjective (syzygyOut r m).hom := by
  rcases m with _ | _ | n
  · exact r.surjective_π
  · rintro ⟨y, hy⟩; obtain ⟨x, hx⟩ := (r.exact_d_π y).mp (LinearMap.mem_ker.mp hy)
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨y, hy⟩; obtain ⟨x, hx⟩ := (r.exact_d_d n y).mp (LinearMap.mem_ker.mp hy)
    exact ⟨x, Subtype.ext hx⟩
private theorem syzygy_exact {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) (m : ℕ) :
    Function.Exact (syzygyIn r m).hom (syzygyOut r m).hom := by
  rcases m with _ | _ | n <;> intro x
  · exact ⟨fun h ↦ ⟨⟨x, LinearMap.mem_ker.mpr h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ LinearMap.mem_ker.mp y.2⟩
  · exact ⟨fun h ↦ ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ Subtype.ext (hy ▸ LinearMap.mem_ker.mp y.2)⟩
  · exact ⟨fun h ↦ ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ Subtype.ext (hy ▸ LinearMap.mem_ker.mp y.2)⟩
private theorem syzygyOut_comp_syzygyIn {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) (m : ℕ) :
    syzygyOut r (m + 1) ≫ syzygyIn r m = r.differential m := by
  cases m <;> exact GradedModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
private theorem koszulDegreeChainMap_syzygy_exact {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading)
    (m : ℕ) (j : ℤ) (i : ℕ) :
    Function.Injective (koszulDegreeChainMap (syzygyIn r m) j i) ∧
      Function.Surjective (koszulDegreeChainMap (syzygyOut r m) j i) ∧
      Function.Exact (koszulDegreeChainMap (syzygyIn r m) j i)
        (koszulDegreeChainMap (syzygyOut r m) j i) := by
  refine ⟨fun c₁ c₂ h ↦ funext fun t ↦ Subtype.ext <| syzygyIn_injective r m <|
      congrArg Subtype.val (congrFun h t), fun c ↦ ?_, fun c ↦ ?_⟩
  · choose w hw using fun t ↦ syzygyOut_surjective r m (c t).1
    refine ⟨fun t ↦ DirectSum.decompose (r.termObj m).grading.piece (w t) (j - (i : ℤ)),
      funext fun t ↦ Subtype.ext ?_⟩
    rw [coe_koszulDegreeChainMap_apply]
    have hmap := (syzygyOut r m).isHomogeneous.map_decompose (j - (i : ℤ)) (w t)
    rw [add_zero, hw t, DirectSum.decompose_of_mem_same _ (c t).2] at hmap; exact hmap
  · refine ⟨fun hc ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · choose z hz using fun t ↦ (syzygy_exact r m _).mp (congrArg Subtype.val (congrFun hc t))
      refine ⟨fun t ↦ ⟨z t, ?_⟩, funext fun t ↦ Subtype.ext (hz t)⟩
      cases m with
      | zero => have hzt : (z t).1 = (c t).1 := hz t
                exact (InternalGrading.mem_ker_piece _ _).mpr (hzt ▸ (c t).2)
      | succ n => have hzt : (z t).1 = (c t).1 := hz t
                  exact (InternalGrading.mem_ker_piece _ _).mpr (hzt ▸ (c t).2)
    · subst ha; exact funext fun t ↦ Subtype.ext ((syzygy_exact r m _).mpr ⟨(a t).1, rfl⟩)
variable [Fintype V] [LinearOrder V]
private theorem exists_sum_X_mul_of_mem_pos {a : MvPolynomial V k}
    (ha : a ∈ ⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) :
    ∃ g : V → MvPolynomial V k, a = ∑ v : V, MvPolynomial.X v * g v := by
  let J : Ideal (MvPolynomial V k) :=
    { carrier := {p | ∃ g : V → MvPolynomial V k, p = ∑ v : V, MvPolynomial.X v * g v}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
        ⟨g₁ + g₂, by simp [hg₁, hg₂, mul_add, Finset.sum_add_distrib]⟩
      smul_mem' := fun r _ ⟨g, hg⟩ ↦ ⟨fun v ↦ r * g v, by
        rw [smul_eq_mul, hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩ }
  have hXmem : ∀ v₀ : V, MvPolynomial.X v₀ ∈ J := fun v₀ ↦ ⟨fun v ↦ if v = v₀ then 1 else 0, by
    rw [Finset.sum_eq_single v₀]; · simp
    · intro v _ hne; simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ v₀) h⟩
  refine (show (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) ≤ J.restrictScalars k from ?_) ha
  refine iSup_le fun q ↦ iSup_le fun hq f hf ↦ ?_
  lift q to ℕ using hq.le
  rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [MvPolynomial.as_sum f]; refine J.sum_mem fun d hd ↦ ?_
  have hdeg : d.degree = q := by
    by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (hf.coeff_eq_zero (by simpa using hne))
  have hsupp : d.support.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    simp [hempty] at hdeg; omega
  obtain ⟨v₀, hv₀⟩ := hsupp
  have h1 : Finsupp.single v₀ 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀))
  rw [show MvPolynomial.monomial d (f.coeff d) =
    MvPolynomial.monomial (d - Finsupp.single v₀ 1) (f.coeff d) * MvPolynomial.X v₀ by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le h1]]
  exact J.mul_mem_left _ (hXmem v₀)
private theorem mem_range_koszulDegreeBoundary_zero_of_mem_pos
    {P : GradedModuleCat.{u} (mvPolynomialGrade V k)} {j : ℤ} (c : koszulDegreeChain P j 0)
    (hc : ∀ t, (c t : P) ∈ (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) • (⊤ : Submodule k P)) :
    c ∈ LinearMap.range (koszulDegreeBoundary P j 0) := by
  classical
  let t₀ : Set.powersetCard V 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ t : Set.powersetCard V 0, t = t₀ := fun t ↦
    Subtype.ext (Finset.card_eq_zero.mp t.prop)
  obtain ⟨y, hy⟩ : ∃ y : V → P, (c t₀ : P) = ∑ v : V, (MvPolynomial.X v : MvPolynomial V k) • y v :=
    Submodule.smul_induction_on (p := fun w ↦
        ∃ y : V → P, w = ∑ v : V, (MvPolynomial.X v : MvPolynomial V k) • y v) (hc t₀)
      (fun a ha x _ ↦ let ⟨g, hg⟩ := exists_sum_X_mul_of_mem_pos ha
        ⟨fun v ↦ g v • x, by simp [hg, Finset.sum_smul, mul_smul]⟩)
      (fun _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦
        ⟨y₁ + y₂, by simp [hy₁, hy₂, smul_add, Finset.sum_add_distrib]⟩)
  let proj (p : ℤ) : P →ₗ[k] P.grading.piece p :=
    (DirectSum.component k ℤ (fun i ↦ P.grading.piece i) p).comp
      (DirectSum.decomposeLinearEquiv P.grading.piece).toLinearMap
  have hproj : ∀ (p : ℤ) (w : P), (proj p w : P) = DirectSum.decompose P.grading.piece w p :=
    fun _ _ ↦ rfl
  let u : V → P.grading.piece (j - ((0 + 1 : ℕ) : ℤ)) := fun v ↦ ⟨(proj (j - 1) (y v) : P), by simp⟩
  have hdecomp : (c t₀ : P) = ∑ v : V, (MvPolynomial.X v : MvPolynomial V k) • (u v : P) := by
    have hj : (c t₀ : P) ∈ P.grading.piece j := by simpa using (c t₀).2
    calc (c t₀ : P) = (proj j (c t₀ : P) : P) := by
          rw [hproj, DirectSum.decompose_of_mem_same P.grading.piece hj]
      _ = ∑ v : V, (proj j ((MvPolynomial.X v : MvPolynomial V k) • y v) : P) := by
          rw [hy, map_sum, Submodule.coe_sum]
      _ = ∑ v : V, (MvPolynomial.X v : MvPolynomial V k) • (u v : P) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          conv_lhs => rw [← DirectSum.sum_support_decompose P.grading.piece (y v)]
          rw [Finset.smul_sum, map_sum, Submodule.coe_sum, Finset.sum_eq_single (j - 1)]
          · rw [hproj]; refine DirectSum.decompose_of_mem_same P.grading.piece ?_
            have hm : (MvPolynomial.X v : MvPolynomial V k) •
                (DirectSum.decompose P.grading.piece (y v) (j - 1) : P) ∈
                P.grading.piece (1 + (j - 1)) :=
              SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialGrade_one V k v)
                (DirectSum.decompose P.grading.piece (y v) (j - 1)).2
            rwa [show (1 : ℤ) + (j - 1) = j by omega] at hm
          · intro p _ hp; rw [hproj]
            have hm : (MvPolynomial.X v : MvPolynomial V k) •
                (DirectSum.decompose P.grading.piece (y v) p : P) ∈ P.grading.piece (1 + p) :=
              SetLike.GradedSMul.smul_mem (X_mem_mvPolynomialGrade_one V k v)
                (DirectSum.decompose P.grading.piece (y v) p).2
            exact DirectSum.decompose_of_mem_ne P.grading.piece hm (by omega)
          · intro hnot
            simp [DFinsupp.notMem_support_iff.mp hnot]
  let c₁ : koszulDegreeChain P j 1 := fun s ↦
    u (s.val.min' (Finset.card_pos.mp (by rw [s.prop]; omega)))
  refine ⟨c₁, funext fun t ↦ Subtype.ext ?_⟩
  rw [huniq t, coe_koszulDegreeBoundary_apply, hdecomp]
  have hfilt : ∀ w : V, w ∈ Finset.univ.filter (· ∉ t₀.val) := fun w ↦ by simp [t₀]
  refine Finset.sum_bij (fun v _ ↦ v.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w _ ↦ ⟨⟨w, hfilt w⟩, Finset.mem_attach _ _, rfl⟩) fun v _ ↦ ?_
  rw [show koszulFinsetSign k t₀.val v.1 = 1 by simp [koszulFinsetSign_def, t₀], one_smul]
  dsimp only [c₁]
  rw [show (powersetCardInsert t₀ (Finset.mem_filter.mp v.2).2).val.min'
    (by simp [powersetCardInsert, t₀]) = v.1 by simp [powersetCardInsert, t₀]]
/-- **Koszul homology formula for graded Betti numbers**: for any finitely generated graded
`MvPolynomial V k`-module `M` (`[Field k] [Fintype V] [LinearOrder V]`), `polyBetti M i j` equals
the `k`-vector space dimension `Module.finrank k (koszulDegreeHomology M j i)`. -/
theorem polyBetti_eq_finrank_koszulDegreeHomology
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (i : ℕ) (j : ℤ) :
    polyBetti M i j = Module.finrank k (koszulDegreeHomology M j i) := by
  classical
  obtain ⟨I, hI, d, r, hr, hiso⟩ := exists_minimal_free_resolution M
  let eIso : ∀ n, r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) (d n) :=
    fun n ↦ (hiso n).some
  have hterm_exact : ∀ (m q : ℕ), LinearMap.ker (koszulDegreeBoundary (r.termObj m) j q) ≤
      LinearMap.range (koszulDegreeBoundary (r.termObj m) j (q + 1)) := fun m q x hx ↦ by
    have : Subsingleton (koszulDegreeHomology
        (GradedModuleCat.free (mvPolynomialGrade V k) (d m)) j (q + 1)) :=
      subsingleton_koszulDegreeHomology_free_succ (d m) j q
    have : Subsingleton (koszulDegreeHomology (r.termObj m) j (q + 1)) :=
      (koszulDegreeHomologyEquivOfIso (eIso m) j (q + 1)).toEquiv.subsingleton
    let z : LinearMap.ker (koszulDegreeOutBoundary (r.termObj m) j (q + 1)) := ⟨x, hx⟩
    exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range
      (koszulDegreeBoundary (r.termObj m) j (q + 1))).comap
        (LinearMap.ker (koszulDegreeOutBoundary (r.termObj m) j (q + 1))).subtype)).mp
      (Subsingleton.elim (Submodule.Quotient.mk z : koszulDegreeHomology (r.termObj m) j (q + 1)) 0)
  have hmin_zero : ∀ m : ℕ, LinearMap.range (koszulDegreeChainMap (syzygyIn r m) j 0) ≤
      LinearMap.range (koszulDegreeBoundary (r.termObj m) j 0) := by
    rintro m _ ⟨c, rfl⟩; refine mem_range_koszulDegreeBoundary_zero_of_mem_pos _ fun t ↦ ?_
    obtain ⟨w, hw⟩ := syzygyOut_surjective r (m + 1) (c t).1
    rw [coe_koszulDegreeChainMap_apply, show (syzygyIn r m).hom (c t).1 = r.d m w from
      hw ▸ DFunLike.congr_fun (congrArg GradedModuleCat.Hom.hom (syzygyOut_comp_syzygyIn r m)) w]
    exact GradedProjectiveResolution.isMinimal_iff.mp hr m w
  have hzero_iso : ∀ m : ℕ, koszulDegreeHomology (syzygyObj r m) j 0 ≃ₗ[k]
      koszulDegreeHomology (r.termObj m) j 0 := fun m ↦
    (koszulDegreeHomologyZeroEquiv _ j).trans <|
      (shortExactHomologyZeroEquiv
        (koszulDegreeBoundary (r.termObj m) j 0) (koszulDegreeBoundary (syzygyObj r m) j 0)
        (koszulDegreeChainMap (syzygyIn r m) j 0)
        (koszulDegreeChainMap (syzygyOut r m) j 1) (koszulDegreeChainMap (syzygyOut r m) j 0)
        (koszulDegreeChainMap_syzygy_exact r m j 1).2.1
        (koszulDegreeChainMap_syzygy_exact r m j 0).2.1
        (koszulDegreeChainMap_syzygy_exact r m j 0).2.2
        (koszulDegreeBoundary_comp_koszulDegreeChainMap (syzygyOut r m) j 0)
        (hmin_zero m)).symm.trans (koszulDegreeHomologyZeroEquiv _ j).symm
  have hstep_iso : ∀ (m q : ℕ), koszulDegreeHomology (syzygyObj r m) j (q + 1) ≃ₗ[k]
      koszulDegreeHomology (syzygyObj r (m + 1)) j q := fun m q ↦
    shortExactHomologyShiftEquiv
      (koszulDegreeBoundary (syzygyObj r (m + 1)) j q)
      (koszulDegreeOutBoundary (syzygyObj r (m + 1)) j q)
      (koszulDegreeBoundary (r.termObj m) j (q + 1))
      (koszulDegreeBoundary (r.termObj m) j q) (koszulDegreeOutBoundary (r.termObj m) j q)
      (koszulDegreeBoundary (syzygyObj r m) j (q + 1)) (koszulDegreeBoundary (syzygyObj r m) j q)
      (koszulDegreeChainMap (syzygyIn r m) j (q + 1)) (koszulDegreeChainMap (syzygyIn r m) j q)
      (koszulDegreePrevChainMap (syzygyIn r m) j q) (koszulDegreeChainMap (syzygyOut r m) j (q + 2))
      (koszulDegreeChainMap (syzygyOut r m) j (q + 1)) (koszulDegreeChainMap (syzygyOut r m) j q)
      (koszulDegreeChainMap_syzygy_exact r m j q).1
      (by cases q with
        | zero => exact fun _ _ _ ↦ funext fun x ↦ PEmpty.elim x
        | succ q' => exact (koszulDegreeChainMap_syzygy_exact r m j q').1)
      (koszulDegreeChainMap_syzygy_exact r m j (q + 2)).2.1
      (koszulDegreeChainMap_syzygy_exact r m j (q + 1)).2.1
      (koszulDegreeChainMap_syzygy_exact r m j (q + 1)).2.2
      (koszulDegreeChainMap_syzygy_exact r m j q).2.2
      (koszulDegreeBoundary_comp_koszulDegreeChainMap (syzygyIn r m) j q)
      (koszulDegreeOutBoundary_comp_koszulDegreeChainMap (syzygyIn r m) j q)
      (koszulDegreeBoundary_comp_koszulDegreeChainMap (syzygyOut r m) j (q + 1))
      (koszulDegreeBoundary_comp_koszulDegreeChainMap (syzygyOut r m) j q)
      (koszulDegreeBoundary_comp_eq_zero (r.termObj m) j q)
      (by cases q <;> [rfl; exact koszulDegreeBoundary_comp_eq_zero (r.termObj m) j _])
      (hterm_exact m q) fun a₁ ha₁ ↦ by
        cases q with
        | zero => exact hmin_zero m ⟨a₁, rfl⟩
        | succ q' =>
            refine hterm_exact m q' (LinearMap.mem_ker.mpr ?_)
            have ha₁' : koszulDegreeBoundary (syzygyObj r (m + 1)) j q' a₁ = 0 :=
              LinearMap.mem_ker.mp ha₁
            have hcomm := LinearMap.congr_fun
              (koszulDegreeBoundary_comp_koszulDegreeChainMap (syzygyIn r m) j q') a₁
            dsimp only [LinearMap.comp_apply] at hcomm; rw [hcomm, ha₁', map_zero]
  have hind : ∀ (n m : ℕ), Nonempty (koszulDegreeHomology (syzygyObj r m) j n ≃ₗ[k]
      koszulDegreeHomology (r.termObj (m + n)) j 0) :=
    Nat.rec (fun m ↦ ⟨hzero_iso m⟩) fun q ih m ↦
      ⟨(hstep_iso m q).trans (Nat.add_right_comm m 1 q ▸ (ih (m + 1)).some)⟩
  obtain ⟨eTop⟩ := hind i 0
  have h0 : koszulDegreeHomology M j i ≃ₗ[k] koszulDegreeHomology (r.termObj i) j 0 :=
    Eq.ndrec (motive := fun n ↦ koszulDegreeHomology M j i ≃ₗ[k]
      koszulDegreeHomology (r.termObj n) j 0) eTop (Nat.zero_add i)
  rw [polyBetti_eq_card_of_minimal_free hr (eIso i) j, h0.finrank_eq,
    (koszulDegreeHomologyEquivOfIso (eIso i) j 0).finrank_eq,
    finrank_koszulDegreeHomology_free_zero (d i) j]
end SyzygyAndPolyBetti
end MvPolynomial
