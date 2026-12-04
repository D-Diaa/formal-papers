/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SplittingField.Construction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.ProP.Marked.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.Hensel
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Local `p`-group realization and Hensel perturbation for Schacher's theorem

This module provides the local ingredients for Schacher's theorem that every finite group is
Brauer admissible over some number field:

1. **Local realization of finite `p`-groups** (`exists_local_isGalois_mulEquiv_of_isPGroup`):
   given a prime `p`, a finite `p`-group `P`, and a finite extension `E / ℚ_[p]` containing `ζ_p`
   (and `ζ_4` when `p = 2`) of degree `[E : ℚ_[p]] ≥ 2 |P|`, the maximal pro-`p` Galois group
   `G_E(p)` has a Demushkin `q ≠ 2` presentation whose even-indexed generators can be killed to
   surject onto `P`. The kernel cuts out a finite Galois extension `M / E` with `Gal(M/E) ≃* P`.

2. **Local degree-`n` separable model** (`exists_local_separable_model`):
   given a subgroup `P ≤ G` of a finite group `G` and a finite Galois extension `M / E` with
   `Gal(M/E) ≃* P`, multiplying `[G : P]` disjoint integral shifts of the minimal polynomial of an
   integral primitive element produces a monic polynomial `h ∈ 𝒪[E][X]` of degree `|G|` that is
   separable, has `M` as splitting field over `E`, and whose `Gal(M/E)`-action on `h.rootSet M` is
   equivariantly isomorphic to the left-multiplication action of `P` on `G`.

3. **Hensel perturbation with root-action preservation** (`exists_local_perturbation_bound`):
   any monic `f ∈ 𝒪[E][X]` of the same degree whose coefficients agree with `h` modulo a
   sufficiently high power `𝓂[E] ^ T` is again separable, has `M` as splitting field over `E`,
   and admits a `Gal(M/E)`-equivariant bijection `h.rootSet M ≃ f.rootSet M`.
-/

public section

noncomputable section

open Polynomial ValuativeRel IsLocalRing IsDiscreteValuationRing

namespace TauCeti.Algebra

section LocalPGroupRealization

/-- **Local realization of finite `p`-groups over large local fields containing `ζ_p` (and `ζ_4`
when `p = 2`).** For a nonarchimedean local field `E` finite over `ℚ_[p]` with `[E : ℚ_[p]] ≥ 2 |P|`
and `q(E) ≠ 2`, the Demushkin relator `x₀^q (x₀, x₁)(x₂, x₃)⋯` dies whenever all even-indexed
generators are mapped to `1`, leaving at least `|P|` free odd-indexed generators to surject onto
`P`. -/
theorem exists_local_isGalois_mulEquiv_of_isPGroup
    (p : ℕ) [Fact p.Prime]
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P)
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    (hmu : ∃ ζ : E, IsPrimitiveRoot ζ p)
    (hmu4 : p = 2 → ∃ ζ : E, IsPrimitiveRoot ζ 4)
    (hdeg : 2 * Nat.card P ≤ Module.finrank ℚ_[p] E) :
    ∃ (M : IntermediateField E (SeparableClosure E)),
      FiniteDimensional E M ∧ IsGalois E M ∧ Nonempty ((M ≃ₐ[E] M) ≃* P) := by
  classical
  have hfin := finite_pPowerRootsOfUnity (p := p) (K := E) (hmu.elim fun _ hζ ↦ hζ.neZero'.out)
  have hq : localRootOfUnityOrder p E hfin ≠ 2 := by
    intro hq2
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨ζ, hζ⟩ := hmu4 rfl
      have hdvd : 2 ^ 2 ∣ localRootOfUnityOrder 2 E hfin :=
        (primitiveRoot_pow_iff_dvd_localRootOfUnityOrder_of_finite 2 E hfin 2).mp
          ⟨ζ, by simpa using hζ⟩
      rw [hq2] at hdvd
      omega
    · exact hp2 (prime_eq_two_of_localRootOfUnityOrder_eq_two p E hfin hq2)
  set N := Module.finrank ℚ_[p] E
  set q := localRootOfUnityOrder p E hfin
  set r : freeProP p (Fin (N + 2)) := demushkinWordNeTwo q (N + 2) (freeProPGen p (N + 2))
  obtain ⟨e, -⟩ := absoluteGaloisGroupProP_marked_of_q_ne_two p E hmu hq
  -- Equip `P` with the discrete topology so it is a profinite pro-`p` group.
  let _ : TopologicalSpace P := ⊥
  have _ : DiscreteTopology P := ⟨rfl⟩
  have _ : ContinuousMul P := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousInv P := ⟨continuous_of_discreteTopology⟩
  have _ : IsTopologicalGroup P := {}
  have _ : CompactSpace P := Finite.compactSpace
  have _ : TotallyDisconnectedSpace P := inferInstance
  have _ : T1Space P := inferInstance
  have _ : T2Space P := inferInstance
  let eP : Fin (Nat.card P) ≃ P := (Finite.equivFin P).symm
  -- Send even-indexed generators to `1` and the first `|P|` odd-indexed generators onto `P`.
  let g : Fin (N + 2) → P := fun i ↦
    if h : i.1 % 2 = 1 ∧ i.1 / 2 < Nat.card P then eP ⟨i.1 / 2, h.2⟩ else 1
  have hg_surj : Function.Surjective g := by
    intro y
    let j : Fin (Nat.card P) := eP.symm y
    refine ⟨⟨2 * j.1 + 1, by omega⟩, ?_⟩
    have hcond : (2 * j.1 + 1) % 2 = 1 ∧ (2 * j.1 + 1) / 2 < Nat.card P := by
      refine ⟨by omega, ?_⟩
      have : (2 * j.1 + 1) / 2 = j.1 := by omega
      rw [this]
      exact j.2
    simp only [g, hcond, and_self, ↓reduceDIte]
    have hidx : (⟨(2 * j.1 + 1) / 2, hcond.2⟩ : Fin (Nat.card P)) = j := by
      apply Fin.ext
      dsimp only
      omega
    rw [hidx]
    exact eP.apply_symm_apply y
  let ψ : freeProP p (Fin (N + 2)) →ₜ* P := freeProP.lift hP.isProP g
  have hψ_surj : Function.Surjective ψ := by
    refine freeProP.lift_surjective hP.isProP ?_
    have hrange : Set.range g = Set.univ := hg_surj.range_eq
    rw [hrange, Subgroup.closure_univ]
    exact dense_univ
  have hψ_even : ∀ k : ℕ, k < (N + 2) / 2 → ψ (freeProPGen p (N + 2) (2 * k)) = 1 := by
    intro k hk
    have hlt : 2 * k < N + 2 := by omega
    rw [freeProPGen_of_lt p hlt]
    simp only [ψ, freeProP.lift_of]
    have hne : ¬ ((2 * k) % 2 = 1 ∧ (2 * k) / 2 < Nat.card P) := by omega
    simp [g]
  have hψ_rel : ∀ w ∈ ({r} : Set (freeProP p (Fin (N + 2)))), ψ w = 1 := by
    rintro _ rfl
    have hmap : ψ r = demushkinWordNeTwo q (N + 2) (fun k ↦ ψ (freeProPGen p (N + 2) k)) :=
      map_demushkinWordNeTwo (ψ : freeProP p (Fin (N + 2)) →* P) q (N + 2) (freeProPGen p (N + 2))
    rw [hmap]
    have hmem : demushkinWordNeTwo q (N + 2) (fun k ↦ ψ (freeProPGen p (N + 2) k)) ∈
        (⊥ : Subgroup P) := by
      refine demushkinWordNeTwo_mem (N := (⊥ : Subgroup P)) q (N + 2) ?_ fun i hi ↦ ?_
      · have h0 : ψ (freeProPGen p (N + 2) 0) = 1 := by
          simpa using hψ_even 0 (by omega)
        rw [h0, one_pow]
        exact Subgroup.one_mem _
      · rw [hψ_even i hi]
        exact Subgroup.one_mem _
    exact Subgroup.mem_bot.mp hmem
  let φ₀ : presentedProP p (Fin (N + 2)) {r} →ₜ* P := presentedProP.lift ψ hψ_rel
  have hφ₀_surj : Function.Surjective φ₀ := presentedProP.lift_surjective hψ_rel hψ_surj
  -- Pull back to `AbsoluteGaloisGroup E = Gal(Eˢ / E)`.
  let toField : AbsoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroup E :=
    (absoluteGaloisGroupRestrictEquiv E).symm
  let toPres : Field.absoluteGaloisGroup E →ₜ* presentedProP p (Fin (N + 2)) {r} :=
    (e : absoluteGaloisGroupProP p E →ₜ* _).comp (absoluteGaloisGroupProPQuotientMap p E)
  let φ : AbsoluteGaloisGroup E →ₜ* P := φ₀.comp (toPres.comp toField)
  have hφ_surj : Function.Surjective φ := by
    have hq_surj : Function.Surjective (absoluteGaloisGroupProPQuotientMap p E) := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨x, Subgroup.quotientMkContinuousMonoidHom_apply _ x⟩
    exact hφ₀_surj.comp
      ((e.surjective.comp hq_surj).comp (absoluteGaloisGroupRestrictEquiv E).symm.surjective)
  -- The kernel of `φ` is an open normal subgroup of `AbsoluteGaloisGroup E`.
  let U : OpenNormalSubgroup (AbsoluteGaloisGroup E) :=
    { toSubgroup := (φ : AbsoluteGaloisGroup E →* P).ker
      isOpen' := by
        have hpre : ((φ : AbsoluteGaloisGroup E →* P).ker : Set (AbsoluteGaloisGroup E)) =
            φ ⁻¹' {1} := by
          ext x
          simp
        change IsOpen ((φ : AbsoluteGaloisGroup E →* P).ker : Set (AbsoluteGaloisGroup E))
        rw [hpre]
        exact (isOpen_discrete _).preimage φ.continuous
      isNormal' := MonoidHom.normal_ker _ }
  obtain ⟨M, hfinM, hgalM, hMU⟩ := exists_galoisOpenNormalSubgroup_eq U
  refine ⟨M, hfinM, hgalM, ⟨?_⟩⟩
  have hsub : (galoisSubgroup E M M.val).toSubgroup = (φ : AbsoluteGaloisGroup E →* P).ker := by
    have := congrArg (fun V : OpenNormalSubgroup (AbsoluteGaloisGroup E) ↦ V.toSubgroup) hMU
    simpa [galoisOpenNormalSubgroup_toSubgroup, galoisSubgroup_toSubgroup] using this
  let eq1 : (M ≃ₐ[E] M) ≃* AbsoluteGaloisGroup E ⧸ (galoisSubgroup E M M.val).toSubgroup :=
    (quotientGaloisSubgroupEquiv E M M.val).toMulEquiv.symm
  let eq2 : AbsoluteGaloisGroup E ⧸ (galoisSubgroup E M M.val).toSubgroup ≃*
      AbsoluteGaloisGroup E ⧸ (φ : AbsoluteGaloisGroup E →* P).ker :=
    QuotientGroup.quotientMulEquivOfEq hsub
  let eq3 : AbsoluteGaloisGroup E ⧸ (φ : AbsoluteGaloisGroup E →* P).ker ≃* P :=
    QuotientGroup.quotientKerEquivOfSurjective (φ : AbsoluteGaloisGroup E →* P) hφ_surj
  exact (eq1.trans eq2).trans eq3

end LocalPGroupRealization

section LocalSeparableModel

/-- Right-coset decomposition `G ≃ P × (G ⧸ P)` intertwining left multiplication by `P`. -/
private def equivProdQuotientLeft {G : Type*} [Group G] (P : Subgroup G) :
    G ≃ P × (G ⧸ P) where
  toFun g :=
    let q : G ⧸ P := QuotientGroup.mk (s := P) g⁻¹
    let r : G := Quotient.out q
    have hr : g * r ∈ P := by
      have hmk : QuotientGroup.mk (s := P) r = QuotientGroup.mk (s := P) g⁻¹ :=
        Quotient.out_eq q
      have hrel := QuotientGroup.eq.mp hmk.symm
      simpa using hrel
    (⟨g * r, hr⟩, q)
  invFun pq := (pq.1 : G) * (Quotient.out pq.2)⁻¹
  left_inv g := by simp [mul_assoc]
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    have hq : QuotientGroup.mk (s := P) (((p : G) * (Quotient.out q)⁻¹)⁻¹) = q := by
      rw [mul_inv_rev, inv_inv]
      have h1 : QuotientGroup.mk (s := P) (Quotient.out q * (p : G)⁻¹) =
          QuotientGroup.mk (s := P) (Quotient.out q) := by
        rw [QuotientGroup.eq]
        simp [mul_assoc]
      rw [h1]
      exact Quotient.out_eq q
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [hq]
      simp [mul_assoc]
    · exact hq

private theorem equivProdQuotientLeft_mul {G : Type*} [Group G] (P : Subgroup G)
    (p : P) (g : G) :
    equivProdQuotientLeft P ((p : G) * g) =
      (p * (equivProdQuotientLeft P g).1, (equivProdQuotientLeft P g).2) := by
  have hq : QuotientGroup.mk (s := P) (((p : G) * g)⁻¹) = QuotientGroup.mk (s := P) g⁻¹ := by
    rw [mul_inv_rev, QuotientGroup.eq]
    simp [mul_assoc]
  apply Prod.ext
  · apply Subtype.ext
    simp only [equivProdQuotientLeft, Equiv.coe_fn_mk, hq, Subgroup.coe_mul, mul_assoc]
  · exact hq

/-- Inductively choose `k` shifts in an infinite ring `R` embedded in `M` so that the shifted sets
`{a + c_i | a ∈ S}` are pairwise disjoint. -/
private theorem exists_disjoint_shifts {R M : Type*} [CommRing R] [Infinite R] [CommRing M]
    (ι : R →+* M) (hι : Function.Injective ι) (S : Finset M) :
    ∀ k : ℕ, ∃ c : Fin k → R, ∀ i j : Fin k, ∀ a ∈ S, ∀ b ∈ S,
      a + ι (c i) = b + ι (c j) → i = j := by
  classical
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    -- Forbidden values for `ι (c_new)`: `b + ι (c j) - a` for `j : Fin k` and `a, b ∈ S`.
    let badM : Finset M :=
      (Finset.univ.product (S.product S)).image fun x : Fin k × M × M ↦
        x.2.2 + ι (c x.1) - x.2.1
    have hbadFin : (ι ⁻¹' (badM : Set M)).Finite :=
      badM.finite_toSet.preimage hι.injOn
    obtain ⟨cNew, hcNew⟩ := (Set.infinite_univ.sdiff hbadFin).nonempty
    have hcNew' : ι cNew ∉ badM := fun hmem ↦ hcNew.2 hmem
    refine ⟨Fin.snoc c cNew, fun i j a ha b hb ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h ↦ ?_) j
      exfalso
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      apply hcNew'
      refine Finset.mem_image.mpr ⟨(j', a, b), by simp [ha, hb], ?_⟩
      linear_combination -h
    · refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_) j
      · exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        apply hcNew'
        refine Finset.mem_image.mpr ⟨(i', b, a), by simp [ha, hb], ?_⟩
        linear_combination h
      · simp only [Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (hc i' j' a ha b hb h)

/-- **Local degree-`n` separable model.** Given a finite group `G`, a subgroup `P ≤ G`, a
nonarchimedean local field `E` of characteristic zero, and a finite Galois extension `M / E` with
`e : (M ≃ₐ[E] M) ≃* P`, there exists a monic polynomial `h ∈ 𝒪[E][X]` of degree `|G|` such that
`h_E = h.map (algebraMap 𝒪[E] E)` is separable, has `M` as splitting field over `E`, and admits a
bijection `ψ : G ≃ h_E.rootSet M` intertwining the left action of `P` on `G` with the action of
`Gal(M/E)` on `h_E.rootSet M`. -/
theorem exists_local_separable_model
    (G : Type) [Group G] [Finite G] (P : Subgroup G)
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    (M : Type) [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (e : (M ≃ₐ[E] M) ≃* P) :
    ∃ h : 𝒪[E][X], h.Monic ∧ h.natDegree = Nat.card G ∧
      (h.map (algebraMap 𝒪[E] E)).Separable ∧
      Polynomial.IsSplittingField E M (h.map (algebraMap 𝒪[E] E)) ∧
      ∃ ψ : G ≃ (h.map (algebraMap 𝒪[E] E)).rootSet M,
        ∀ (σ : M ≃ₐ[E] M) (g : G), (ψ ((e σ : G) * g) : M) = σ (ψ g : M) := by
  classical
  -- Install the canonical local-field valuation on `M`.
  let _ : ValuativeRel M := algebraicExtensionValuativeRel E M
  have _ : ValuativeExtension E M := algebraicExtension_valuativeExtension E M
  -- Pick a primitive element `α₀` for `M / E` and scale it by a nonzero `d ∈ 𝒪[E]` to make it
  -- integral in `𝒪[M]`.
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element E M
  obtain ⟨d, hd0, hαint⟩ : ∃ d : 𝒪[E], d ≠ 0 ∧ valuation M (algebraMap 𝒪[E] M d * α₀) ≤ 1 := by
    by_cases hle : valuation M α₀ ≤ 1
    · exact ⟨1, one_ne_zero, by simpa using hle⟩
    · have hα0 : α₀ ≠ 0 := by
        rintro rfl
        simp at hle
      obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation E)
      have hyint : y ∈ 𝒪[E] := (Valuation.mem_integer_iff _ _).mpr hy1.le
      let π : 𝒪[E] := ⟨y, hyint⟩
      have hπ0 : π ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
      have hw := ValuativeRel.isEquiv ((valuation M).comap (algebraMap E M)) (valuation E)
      have hπlt : valuation M (algebraMap E M y) < 1 := by
        simpa using hw.lt_one_iff_lt_one.mpr hy1
      have hπM0 : valuation M (algebraMap E M y) ≠ 0 := by
        simp [hy0]
      -- Find `k : ℕ` such that `valuation M (y ^ k) ≤ (valuation M α₀)⁻¹`.
      let _ : NormedField M := algebraicExtensionNormedField E M
      have hnorm_y : ‖algebraMap E M y‖ < 1 := by
        rw [algebraicExtensionNormedField_norm_algebraMap]
        exact_mod_cast (normalizedAbsoluteValue_lt_one_iff y).mpr hy1
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hα0)) hnorm_y
      refine ⟨π ^ k, pow_ne_zero k hπ0, ?_⟩
      rw [← algebraicExtensionNormedField_norm_le_one_iff hw]
      have hπk : algebraMap 𝒪[E] M (π ^ k) = (algebraMap E M y) ^ k := by
        rw [map_pow, IsScalarTower.algebraMap_apply 𝒪[E] E M]
        rfl
      rw [hπk, norm_mul, norm_pow]
      have hmul := mul_le_mul_of_nonneg_right hk.le (norm_nonneg α₀)
      simpa [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα0)] using hmul
  let α : M := algebraMap 𝒪[E] M d * α₀
  have hdE : algebraMap 𝒪[E] E d ≠ 0 := by
    intro h
    exact hd0 (Subtype.ext h)
  have hα_gen : IntermediateField.adjoin E ({α} : Set M) = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hα_mem : α ∈ IntermediateField.adjoin E ({α} : Set M) :=
      IntermediateField.mem_adjoin_simple_self E α
    have hd_mem : algebraMap E M (algebraMap 𝒪[E] E d) ∈ IntermediateField.adjoin E ({α} : Set M) :=
      IntermediateField.algebraMap_mem _ _
    have hmul : (algebraMap E M (algebraMap 𝒪[E] E d))⁻¹ * α = α₀ := by
      simp only [α, IsScalarTower.algebraMap_apply 𝒪[E] E M]
      rw [inv_mul_cancel_left₀ (by simpa using hdE)]
    rw [← hmul]
    exact mul_mem (inv_mem hd_mem) hα_mem
  -- The minimal polynomial `gE = minpoly E α` lifts to a monic polynomial `g ∈ 𝒪[E][X]`.
  let gE : E[X] := minpoly E α
  have hgE_mon : gE.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hgE_irr : Irreducible gE := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hgE_sep : gE.Separable := PerfectField.separable_of_irreducible hgE_irr
  have hgE_splits : (gE.map (algebraMap E M)).Splits :=
    Normal.splits (F := E) (K := M) inferInstance α
  have hα_isInt : IsIntegral 𝒪[E] α :=
    (Valuation.Integers.isIntegral_iff_valuation_le_one
      (Valuation.integer.integers (valuation E)) α).mpr hαint
  have hgE_lifts : gE ∈ Polynomial.lifts (algebraMap 𝒪[E] E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hcoeff : gE.coeff n ∈ 𝒪[E] := by
      let _ := normalizedNontriviallyNormedField E
      let _ := algebraicExtensionNormedField E M
      have hnorm : ‖α‖ ≤ 1 := by
        have hw := ValuativeRel.isEquiv ((valuation M).comap (algebraMap E M)) (valuation E)
        exact (algebraicExtensionNormedField_norm_le_one_iff hw α).mpr hαint
      have hle : ‖gE.coeff n‖ ≤ 1 := (spectralValue_le_one_iff hgE_mon).1 hnorm n
      exact (mem_integer_iff_normalizedAbsoluteValue_le_one _).2
        (by exact_mod_cast (normalizedNormedField_norm_def (gE.coeff n)).symm.trans_le hle)
    exact ⟨⟨gE.coeff n, hcoeff⟩, rfl⟩
  obtain ⟨g, hg_map, -, hg_mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hgE_lifts hgE_mon
  have hg_deg : g.natDegree = Nat.card P := by
    have h1 : g.natDegree = gE.natDegree := by
      rw [← hg_map, hg_mon.natDegree_map]
    have h2 : gE.natDegree = Module.finrank E M := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα_gen,
        IntermediateField.finrank_top']
    rw [h1, h2, ← IsGalois.card_aut_eq_finrank E M, Nat.card_congr e.toEquiv]
  -- Conjugates of `α` in `M` are pairwise distinct.
  have hconj_inj : Function.Injective (fun σ : M ≃ₐ[E] M ↦ σ α) := by
    intro σ τ hστ
    have hfix : ∀ x ∈ IntermediateField.adjoin E ({α} : Set M), σ x = τ x := by
      intro x hx
      have hle : IntermediateField.adjoin E ({α} : Set M) ≤
          (AlgHom.equalizer (σ : M →ₐ[E] M) (τ : M →ₐ[E] M)).toIntermediateField
            (fun y hy ↦ by
              have hy' : σ y = τ y := hy
              change σ y⁻¹ = τ y⁻¹
              rw [map_inv₀, map_inv₀, hy']) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact hστ
      exact hle hx
    ext x
    exact hfix x (hα_gen.symm ▸ trivial)
  have hconj_root : ∀ σ : M ≃ₐ[E] M, σ α ∈ gE.rootSet M := by
    intro σ
    rw [mem_rootSet_of_ne hgE_mon.ne_zero]
    simp [gE, Polynomial.aeval_algHom_apply]
  -- Choose `[G : P]` shifts in `𝒪[E]` separating the `Gal(M/E)`-orbits of `α`.
  let _ : Fintype (M ≃ₐ[E] M) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ P) := Fintype.ofFinite _
  let S : Finset M := Finset.univ.image fun σ : M ≃ₐ[E] M ↦ σ α
  have _ : Infinite 𝒪[E] := Infinite.of_injective (Nat.cast : ℕ → 𝒪[E]) fun a b hab ↦
    Nat.cast_injective (R := E) (congrArg Subtype.val hab)
  have hι_inj : Function.Injective (algebraMap 𝒪[E] M) := by
    rw [IsScalarTower.algebraMap_eq 𝒪[E] E M]
    exact (algebraMap E M).injective.comp Subtype.val_injective
  let eQ : G ⧸ P ≃ Fin (Fintype.card (G ⧸ P)) := Fintype.equivFin (G ⧸ P)
  obtain ⟨cFin, hcFin⟩ :=
    exists_disjoint_shifts (algebraMap 𝒪[E] M) hι_inj S (Fintype.card (G ⧸ P))
  let c : (G ⧸ P) → 𝒪[E] := fun q ↦ cFin (eQ q)
  have hc_disj : ∀ q₁ q₂ : G ⧸ P, ∀ σ₁ σ₂ : M ≃ₐ[E] M,
      σ₁ α + algebraMap 𝒪[E] M (c q₁) = σ₂ α + algebraMap 𝒪[E] M (c q₂) →
        q₁ = q₂ ∧ σ₁ = σ₂ := by
    intro q₁ q₂ σ₁ σ₂ heq
    have hq : q₁ = q₂ := eQ.injective <|
      hcFin (eQ q₁) (eQ q₂) (σ₁ α) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (σ₂ α) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) heq
    subst hq
    exact ⟨rfl, hconj_inj (add_right_cancel heq)⟩
  -- Define `h(X) = ∏_{q ∈ G ⧸ P} g(X - c q) ∈ 𝒪[E][X]`.
  let h : 𝒪[E][X] := ∏ q : G ⧸ P, g.comp (X - C (c q))
  have hcomp_mon (q : G ⧸ P) : (g.comp (X - C (c q))).Monic :=
    hg_mon.comp (monic_X_sub_C _) (by simp)
  have hcomp_deg (q : G ⧸ P) : (g.comp (X - C (c q))).natDegree = Nat.card P := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one, hg_deg]
  have hh_mon : h.Monic := monic_prod_of_monic _ _ fun q _ ↦ hcomp_mon q
  have hh_deg : h.natDegree = Nat.card G := by
    rw [natDegree_prod_of_monic _ _ fun q _ ↦ hcomp_mon q]
    simp only [hcomp_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, mul_comm, ← Subgroup.index_eq_card,
      Subgroup.card_mul_index]
  -- Compute the mapped polynomial `hE = h.map (algebraMap 𝒪[E] E)` and its roots in `M`.
  let hE : E[X] := h.map (algebraMap 𝒪[E] E)
  have hhE_mon : hE.Monic := hh_mon.map _
  have hhE_deg : hE.natDegree = Nat.card G := by rw [hh_mon.natDegree_map, hh_deg]
  have hhE_eq : hE = ∏ q : G ⧸ P, gE.comp (X - C (algebraMap 𝒪[E] E (c q))) := by
    simp only [hE, h, Polynomial.map_prod, Polynomial.map_comp, hg_map, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  -- Define the explicit bijection `ψ_raw : G → M` sending `g ↔ (p, q)` to `(e.symm p) α + c q`.
  let ψRaw : G → M := fun x ↦
    let pq := equivProdQuotientLeft P x
    (e.symm pq.1) α + algebraMap 𝒪[E] M (c pq.2)
  have hψRaw_inj : Function.Injective ψRaw := by
    intro x y hxy
    have ⟨hq, hσ⟩ := hc_disj _ _ _ _ hxy
    have hp : (equivProdQuotientLeft P x).1 = (equivProdQuotientLeft P y).1 :=
      e.symm.injective hσ
    exact (equivProdQuotientLeft P).injective (Prod.ext hp hq)
  have hψRaw_root : ∀ x : G, ψRaw x ∈ hE.rootSet M := by
    intro x
    rw [mem_rootSet_of_ne hhE_mon.ne_zero, hhE_eq, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (equivProdQuotientLeft P x).2) ?_
    rw [aeval_comp, map_sub, aeval_X, aeval_C,
      ← IsScalarTower.algebraMap_apply 𝒪[E] E M]
    simp only [ψRaw, add_sub_cancel_right]
    exact (mem_rootSet_of_ne hgE_mon.ne_zero).mp (hconj_root _)
  -- Since `hE` has `Nat.card G = hE.natDegree` distinct roots in `M`, `hE` splits and is separable,
  -- and `ψRaw` maps `G` bijectively onto `hE.rootSet M`.
  let ψMap : G → hE.rootSet M := fun x ↦ ⟨ψRaw x, hψRaw_root x⟩
  have hψMap_inj : Function.Injective ψMap := fun x y hxy ↦
    hψRaw_inj (congrArg Subtype.val hxy)
  have hcard_le : Nat.card (hE.rootSet M) ≤ hE.natDegree := by
    rw [Nat.card_coe_set_eq]
    exact Polynomial.ncard_rootSet_le hE M
  have hcard_ge : Nat.card G ≤ Nat.card (hE.rootSet M) :=
    Nat.card_le_card_of_injective ψMap hψMap_inj
  have hcard_eq : Nat.card (hE.rootSet M) = hE.natDegree :=
    le_antisymm hcard_le (hhE_deg ▸ hcard_ge)
  have hψMap_bij : Function.Bijective ψMap :=
    (Nat.bijective_iff_injective_and_card ψMap).mpr ⟨hψMap_inj, hhE_deg.symm.trans hcard_eq.symm⟩
  -- Every root of `hE` in `M` has multiplicity `1` and there are `hE.natDegree` of them, so `hE`
  -- splits in `M` and is separable over `E`.
  have hroots_toFinset :
      (hE.map (algebraMap E M)).roots.toFinset.card = Nat.card (hE.rootSet M) := by
    rw [Nat.card_coe_set_eq, rootSet_def, Set.ncard_coe_finset, aroots_def]
  have hroots_card_ge : hE.natDegree ≤ (hE.map (algebraMap E M)).roots.card := by
    have h1 :
        (hE.map (algebraMap E M)).roots.toFinset.card ≤ (hE.map (algebraMap E M)).roots.card :=
      Multiset.toFinset_card_le _
    omega
  have hroots_card_eq :
      (hE.map (algebraMap E M)).roots.card = (hE.map (algebraMap E M)).natDegree :=
    le_antisymm (Polynomial.card_roots' _) (by rwa [hhE_mon.natDegree_map])
  have hhE_splits : (hE.map (algebraMap E M)).Splits :=
    Polynomial.splits_iff_card_roots.mpr hroots_card_eq
  have hnodup : (hE.map (algebraMap E M)).roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, hroots_toFinset, hcard_eq, hroots_card_eq,
      hhE_mon.natDegree_map]
  have hhE_sep : hE.Separable :=
    (Polynomial.nodup_aroots_iff_of_splits hhE_mon.ne_zero hhE_splits).mp hnodup
  -- `M` is generated over `E` by `hE.rootSet M`, since `α + c q₀ ∈ hE.rootSet M` for `q₀ = [1]`.
  have hhE_adjoin : Algebra.adjoin E (hE.rootSet M) = ⊤ := by
    have hα_mem : α ∈ Algebra.adjoin E (hE.rootSet M) := by
      let q₀ : G ⧸ P := QuotientGroup.mk (s := P) (1 : G)
      let x₀ : G := (equivProdQuotientLeft P).symm (1, q₀)
      have hx₀_root : ψRaw x₀ ∈ hE.rootSet M := hψRaw_root x₀
      have hψx₀ : ψRaw x₀ = α + algebraMap E M (algebraMap 𝒪[E] E (c q₀)) := by
        simp [ψRaw, x₀, IsScalarTower.algebraMap_apply 𝒪[E] E M]
      have hsub : α = ψRaw x₀ - algebraMap E M (algebraMap 𝒪[E] E (c q₀)) := by
        rw [hψx₀, add_sub_cancel_right]
      rw [hsub]
      exact sub_mem (Algebra.subset_adjoin hx₀_root) (Subalgebra.algebraMap_mem _ _)
    rw [eq_top_iff]
    intro x _
    have htop : x ∈ (IntermediateField.adjoin E ({α} : Set M)).toSubalgebra := by
      rw [hα_gen]; trivial
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ ↦ (Algebra.IsIntegral.isIntegral y).isAlgebraic)] at htop
    exact (Algebra.adjoin_le (by rintro _ rfl; exact hα_mem)) htop
  have hhE_splitField : Polynomial.IsSplittingField E M hE :=
    ⟨hhE_splits, hhE_adjoin⟩
  refine ⟨h, hh_mon, hh_deg, hhE_sep, hhE_splitField, Equiv.ofBijective ψMap hψMap_bij, ?_⟩
  intro σ g0
  simp only [Equiv.ofBijective_apply, ψMap, ψRaw, equivProdQuotientLeft_mul, map_mul,
    e.symm_apply_apply, AlgEquiv.mul_apply, map_add]
  congr 1
  rw [IsScalarTower.algebraMap_apply 𝒪[E] E M, AlgEquiv.commutes]

end LocalSeparableModel

section LocalPerturbation

/-- An algebra automorphism of a finite extension `M / E` of local fields preserves
`addVal 𝒪[M]`. -/
private theorem addVal_integerRingEquiv_eq
    {E M : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field M] [Algebra E M] [FiniteDimensional E M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension E M] (σ : M ≃ₐ[E] M) (x : 𝒪[M]) :
    addVal 𝒪[M] (σ.integerRingEquiv x) = addVal 𝒪[M] x := by
  have hmap : Ideal.map (σ.integerRingEquiv : 𝒪[M] →+* 𝒪[M]) 𝓂[M] = 𝓂[M] := by
    calc Ideal.map (σ.integerRingEquiv : 𝒪[M] →+* 𝒪[M]) 𝓂[M]
        = Ideal.map (σ.integerRingEquiv : 𝒪[M] →+* 𝒪[M])
            (Ideal.comap (σ.integerRingEquiv : 𝒪[M] →+* 𝒪[M]) 𝓂[M]) := by
          rw [IsLocalRing.maximalIdeal_comap]
      _ = 𝓂[M] := Ideal.map_comap_of_surjective _ σ.integerRingEquiv.surjective 𝓂[M]
  have hmap_symm : Ideal.map (σ.integerRingEquiv.symm : 𝒪[M] →+* 𝒪[M]) 𝓂[M] = 𝓂[M] := by
    calc Ideal.map (σ.integerRingEquiv.symm : 𝒪[M] →+* 𝒪[M]) 𝓂[M]
        = Ideal.map (σ.integerRingEquiv.symm : 𝒪[M] →+* 𝒪[M])
            (Ideal.comap (σ.integerRingEquiv.symm : 𝒪[M] →+* 𝒪[M]) 𝓂[M]) := by
          rw [IsLocalRing.maximalIdeal_comap]
      _ = 𝓂[M] := Ideal.map_comap_of_surjective _ σ.integerRingEquiv.symm.surjective 𝓂[M]
  have hiff : ∀ n : ℕ, σ.integerRingEquiv x ∈ 𝓂[M] ^ n ↔ x ∈ 𝓂[M] ^ n := by
    intro n
    constructor
    · intro h
      have h1 := Ideal.mem_map_of_mem (σ.integerRingEquiv.symm : 𝒪[M] →+* 𝒪[M]) h
      rw [Ideal.map_pow, hmap_symm] at h1
      change σ.integerRingEquiv.symm (σ.integerRingEquiv x) ∈ 𝓂[M] ^ n at h1
      rwa [σ.integerRingEquiv.symm_apply_apply] at h1
    · intro h
      have h1 := Ideal.mem_map_of_mem (σ.integerRingEquiv : 𝒪[M] →+* 𝒪[M]) h
      rwa [Ideal.map_pow, hmap] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hσx0 : σ.integerRingEquiv x ≠ 0 :=
    (map_ne_zero_iff _ σ.integerRingEquiv.injective).mpr hx0
  obtain ⟨a, ha⟩ : ∃ a : ℕ, addVal 𝒪[M] x = a :=
    ⟨(addVal 𝒪[M] x).toNat, (ENat.natCast_toNat ((addVal_eq_top_iff).not.mpr hx0)).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, addVal 𝒪[M] (σ.integerRingEquiv x) = b :=
    ⟨(addVal 𝒪[M] (σ.integerRingEquiv x)).toNat,
      (ENat.natCast_toNat ((addVal_eq_top_iff).not.mpr hσx0)).symm⟩
  rw [ha, hb]
  have hab : b ≤ a := by
    have h1 : x ∈ 𝓂[M] ^ b :=
      (hiff b).mp ((TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
        (by rw [hb]))
    have h2 : (b : ℕ∞) ≤ addVal 𝒪[M] x :=
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp h1
    rw [ha] at h2
    exact_mod_cast h2
  have hba : a ≤ b := by
    have h1 : σ.integerRingEquiv x ∈ 𝓂[M] ^ a :=
      (hiff a).mpr ((TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal).mpr
        (by rw [ha]))
    have h2 : (a : ℕ∞) ≤ addVal 𝒪[M] (σ.integerRingEquiv x) :=
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp h1
    rw [hb] at h2
    exact_mod_cast h2
  exact congrArg Nat.cast (le_antisymm hab hba)

/-- **Hensel perturbation with Galois-equivariant root bijection.** Let `E` be a nonarchimedean
local field of characteristic zero, `M / E` a finite Galois extension, and `h ∈ 𝒪[E][X]` a monic
polynomial whose image `hE ∈ E[X]` is separable with splitting field `M`. Then there is a precision
`T : ℕ` such that every monic `f ∈ 𝒪[E][X]` of the same degree congruent to `h` modulo `𝓂[E] ^ T`
is again separable, has `M` as splitting field over `E`, and admits a `Gal(M/E)`-equivariant
bijection `hE.rootSet M ≃ fE.rootSet M`. -/
theorem exists_local_perturbation_bound
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    (M : Type) [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (h : 𝒪[E][X]) (hh_mon : h.Monic)
    (hh_sep : (h.map (algebraMap 𝒪[E] E)).Separable)
    (hh_split : Polynomial.IsSplittingField E M (h.map (algebraMap 𝒪[E] E))) :
    ∃ T : ℕ, ∀ f : 𝒪[E][X], f.Monic → f.natDegree = h.natDegree →
      (∀ i : ℕ, f.coeff i - h.coeff i ∈ 𝓂[E] ^ T) →
      (f.map (algebraMap 𝒪[E] E)).Separable ∧
        Polynomial.IsSplittingField E M (f.map (algebraMap 𝒪[E] E)) ∧
        ∃ φ : (h.map (algebraMap 𝒪[E] E)).rootSet M ≃ (f.map (algebraMap 𝒪[E] E)).rootSet M,
          ∀ (σ : M ≃ₐ[E] M) (r r' : (h.map (algebraMap 𝒪[E] E)).rootSet M),
            (r' : M) = σ (r : M) → (φ r' : M) = σ (φ r : M) := by
  classical
  -- Equip `M` with its unique local-field valuation and topology extending `E`.
  let _ : ValuativeRel M := algebraicExtensionValuativeRel E M
  let _ : TopologicalSpace M := algebraicExtensionNormedFieldTopology E M
  have _ : ValuativeExtension E M := algebraicExtension_valuativeExtension E M
  have _ : IsNonarchimedeanLocalField M := finiteExtension_isNonarchimedeanLocalField E M
  have _ : HenselianLocalRing 𝒪[M] := henselianLocalRing_integer M
  let hE : E[X] := h.map (algebraMap 𝒪[E] E)
  let hM : 𝒪[M][X] := h.map (algebraMap 𝒪[E] 𝒪[M])
  have hhM_map : hM.map (algebraMap 𝒪[M] M) = hE.map (algebraMap E M) := by
    simp only [hM, hE, Polynomial.map_map]
    congr 1
  -- Every root of `hE` in `M` is integral over `𝒪[E]`, hence lies in `𝒪[M]`.
  have hroot_mem (r : hE.rootSet M) : (r : M) ∈ 𝒪[M] := by
    rw [integerRing_eq_integralClosure E M, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    refine ⟨h, hh_mon, ?_⟩
    have hr := aeval_eq_zero_of_mem_rootSet r.2
    rw [aeval_def, eval₂_map] at hr
    simpa [aeval_def, IsScalarTower.algebraMap_eq 𝒪[E] E M] using hr
  let liftRoot (r : hE.rootSet M) : 𝒪[M] := ⟨(r : M), hroot_mem r⟩
  have hlift_root (r : hE.rootSet M) : hM.IsRoot (liftRoot r) := by
    apply Subtype.val_injective
    have hr : (hE.map (algebraMap E M)).eval (r : M) = 0 := by
      have h0 := aeval_eq_zero_of_mem_rootSet r.2
      rwa [aeval_def, eval₂_eq_eval_map] at h0
    rw [← hhM_map] at hr
    change (hM.map (algebraMap 𝒪[M] M)).eval (algebraMap 𝒪[M] M (liftRoot r)) = 0 at hr
    rw [Polynomial.eval_map_apply] at hr
    simpa [Polynomial.IsRoot] using hr
  have hlift_deriv_ne (r : hE.rootSet M) : hM.derivative.eval (liftRoot r) ≠ 0 := by
    intro h0
    have h0M : aeval (r : M) hE.derivative = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, ← Polynomial.derivative_map, ← hhM_map,
        Polynomial.derivative_map]
      change (hM.derivative.map (algebraMap 𝒪[M] M)).eval (algebraMap 𝒪[M] M (liftRoot r)) = 0
      rw [Polynomial.eval_map_apply]
      simpa using congrArg (algebraMap 𝒪[M] M) h0
    exact hh_sep.aeval_derivative_ne_zero (aeval_eq_zero_of_mem_rootSet r.2) h0M
  have hlift_inj : Function.Injective liftRoot := fun r₁ r₂ h12 ↦
    Subtype.ext (congrArg (Subtype.val : 𝒪[M] → M) h12)
  -- Choose `B : ℕ` strictly exceeding all `addVal (hM'(α))` and `addVal (α - α')` (`α ≠ α'`).
  let _ : Fintype (hE.rootSet M) := Fintype.ofFinite _
  let Bderiv : ℕ :=
    Finset.univ.sup fun r : hE.rootSet M ↦ (addVal 𝒪[M] (hM.derivative.eval (liftRoot r))).toNat + 1
  let Bdiff : ℕ :=
    (Finset.univ.product Finset.univ).sup fun p : hE.rootSet M × hE.rootSet M ↦
      if p.1 = p.2 then 0 else (addVal 𝒪[M] (liftRoot p.1 - liftRoot p.2)).toNat + 1
  let B : ℕ := max Bderiv Bdiff
  have hBderiv (r : hE.rootSet M) : addVal 𝒪[M] (hM.derivative.eval (liftRoot r)) < (B : ℕ∞) := by
    have hfin : addVal 𝒪[M] (hM.derivative.eval (liftRoot r)) ≠ ⊤ :=
      (addVal_eq_top_iff).not.mpr (hlift_deriv_ne r)
    have hle : (addVal 𝒪[M] (hM.derivative.eval (liftRoot r))).toNat + 1 ≤ B :=
      (Finset.le_sup (f := fun r : hE.rootSet M ↦
        (addVal 𝒪[M] (hM.derivative.eval (liftRoot r))).toNat + 1) (Finset.mem_univ r)).trans
        (le_max_left _ _)
    rw [← ENat.natCast_toNat hfin]
    exact_mod_cast (Nat.lt_of_succ_le hle)
  have hBdiff (r₁ r₂ : hE.rootSet M) (hne : r₁ ≠ r₂) :
      addVal 𝒪[M] (liftRoot r₁ - liftRoot r₂) < (B : ℕ∞) := by
    have hsub0 : liftRoot r₁ - liftRoot r₂ ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hne (hlift_inj heq)
    have hfin : addVal 𝒪[M] (liftRoot r₁ - liftRoot r₂) ≠ ⊤ :=
      (addVal_eq_top_iff).not.mpr hsub0
    have hle : (addVal 𝒪[M] (liftRoot r₁ - liftRoot r₂)).toNat + 1 ≤ B := by
      have hsup := Finset.le_sup (f := fun p : hE.rootSet M × hE.rootSet M ↦
        if p.1 = p.2 then 0 else (addVal 𝒪[M] (liftRoot p.1 - liftRoot p.2)).toNat + 1)
        (Finset.mk_mem_product (Finset.mem_univ r₁) (Finset.mem_univ r₂))
      simp only [hne, ↓reduceIte] at hsup
      exact hsup.trans (le_max_right _ _)
    rw [← ENat.natCast_toNat hfin]
    exact_mod_cast (Nat.lt_of_succ_le hle)
  -- Set precision `T = 2 * B + 1`.
  refine ⟨2 * B + 1, fun f hf_mon hf_deg hf_close ↦ ?_⟩
  let fE : E[X] := f.map (algebraMap 𝒪[E] E)
  let fM : 𝒪[M][X] := f.map (algebraMap 𝒪[E] 𝒪[M])
  have hfM_map : fM.map (algebraMap 𝒪[M] M) = fE.map (algebraMap E M) := by
    simp only [fM, fE, Polynomial.map_map]
    congr 1
  -- Coefficientwise congruence passes from `𝓂[E] ^ T` to `𝓂[M] ^ T`.
  have hcoeff_mem (i : ℕ) : (fM - hM).coeff i ∈ 𝓂[M] ^ (2 * B + 1) := by
    have h1 : f.coeff i - h.coeff i ∈ 𝓂[E] ^ (2 * B + 1) := hf_close i
    have hle : Ideal.map (algebraMap 𝒪[E] 𝒪[M]) (𝓂[E] ^ (2 * B + 1)) ≤ 𝓂[M] ^ (2 * B + 1) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono
        (Ideal.map_le_iff_le_comap.mpr (IsLocalRing.maximalIdeal_comap _).ge) _
    have hmem := hle (Ideal.mem_map_of_mem (algebraMap 𝒪[E] 𝒪[M]) h1)
    simpa [fM, hM, Polynomial.coeff_sub, Polynomial.coeff_map, map_sub] using hmem
  have heval_mem (x : 𝒪[M]) : fM.eval x - hM.eval x ∈ 𝓂[M] ^ (2 * B + 1) := by
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hcoeff_mem i)
  have hderiv_mem (x : 𝒪[M]) :
      fM.derivative.eval x - hM.derivative.eval x ∈ 𝓂[M] ^ (2 * B + 1) := by
    rw [← Polynomial.eval_sub, ← Polynomial.derivative_sub, Polynomial.eval_eq_sum_range]
    refine Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_
    rw [Polynomial.coeff_derivative]
    exact Ideal.mul_mem_right _ _ (hcoeff_mem (i + 1))
  -- Apply Hensel's lemma with uniqueness at every root `liftRoot r` of `hM`.
  have hhensel (r : hE.rootSet M) :
      ∃! z : 𝒪[M], fM.IsRoot z ∧ (B : ℕ∞) ≤ addVal 𝒪[M] (z - liftRoot r) := by
    have hder_diff : ((2 * B + 1 : ℕ) : ℕ∞) ≤
        addVal 𝒪[M] (fM.derivative.eval (liftRoot r) - hM.derivative.eval (liftRoot r)) :=
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp
        (hderiv_mem (liftRoot r))
    have hder_lt : addVal 𝒪[M] (hM.derivative.eval (liftRoot r)) <
        addVal 𝒪[M] (fM.derivative.eval (liftRoot r) - hM.derivative.eval (liftRoot r)) :=
      (hBderiv r).trans_le
        ((show (B : ℕ∞) ≤ ((2 * B + 1 : ℕ) : ℕ∞) by exact_mod_cast (by omega)).trans hder_diff)
    have hder_eq : addVal 𝒪[M] (fM.derivative.eval (liftRoot r)) =
        addVal 𝒪[M] (hM.derivative.eval (liftRoot r)) := by
      rw [← add_sub_cancel (hM.derivative.eval (liftRoot r)) (fM.derivative.eval (liftRoot r))]
      exact (addVal 𝒪[M]).map_add_eq_of_lt_left hder_lt
    have hdr : addVal 𝒪[M] (fM.derivative.eval (liftRoot r)) < (B : ℕ∞) :=
      hder_eq.symm ▸ hBderiv r
    rw [Polynomial.existsUnique_isRoot_le_addVal_iff fM (liftRoot r) hdr]
    have hev : ((2 * B + 1 : ℕ) : ℕ∞) ≤ addVal 𝒪[M] (fM.eval (liftRoot r)) := by
      have hsub := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mp
        (heval_mem (liftRoot r))
      simpa [(hlift_root r).eq_zero] using hsub
    have hsum : (B : ℕ∞) + addVal 𝒪[M] (fM.derivative.eval (liftRoot r)) ≤
        ((2 * B + 1 : ℕ) : ℕ∞) := by
      have hle1 : (B : ℕ∞) + addVal 𝒪[M] (fM.derivative.eval (liftRoot r)) ≤ (B : ℕ∞) + (B : ℕ∞) :=
        add_le_add le_rfl hdr.le
      have hle2 : (B : ℕ∞) + (B : ℕ∞) ≤ ((2 * B + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast (show B + B ≤ 2 * B + 1 by omega)
      exact hle1.trans hle2
    exact hsum.trans hev
  choose β hβ_spec hβ_uniq using hhensel
  -- `β` is injective on `hE.rootSet M` because balls of radius `B` around distinct roots of `hM`
  -- are disjoint.
  have hβ_inj : Function.Injective β := by
    intro r₁ r₂ heq
    by_contra hne
    have h1 : (B : ℕ∞) ≤ addVal 𝒪[M] (β r₁ - liftRoot r₁) := (hβ_spec r₁).2
    have h2 : (B : ℕ∞) ≤ addVal 𝒪[M] (β r₁ - liftRoot r₂) := heq ▸ (hβ_spec r₂).2
    have hdiff : (B : ℕ∞) ≤ addVal 𝒪[M] (liftRoot r₁ - liftRoot r₂) := by
      have hsub : liftRoot r₁ - liftRoot r₂ = (β r₁ - liftRoot r₂) - (β r₁ - liftRoot r₁) := by ring
      rw [hsub]
      exact (le_min h2 h1).trans ((addVal 𝒪[M]).map_sub _ _)
    exact (hBdiff r₁ r₂ hne).not_ge hdiff
  -- `β` maps into `fE.rootSet M`.
  have hβ_rootE (r : hE.rootSet M) : ((β r : 𝒪[M]) : M) ∈ fE.rootSet M := by
    rw [mem_rootSet_of_ne (hf_mon.map _).ne_zero, aeval_def, eval₂_eq_eval_map]
    change (fE.map (algebraMap E M)).eval ((β r : 𝒪[M]) : M) = 0
    rw [← hfM_map]
    change (fM.map (algebraMap 𝒪[M] M)).eval (algebraMap 𝒪[M] M (β r)) = 0
    rw [Polynomial.eval_map_apply]
    simpa [Polynomial.IsRoot] using congrArg (algebraMap 𝒪[M] M) (hβ_spec r).1.eq_zero
  let φMap : hE.rootSet M → fE.rootSet M := fun r ↦ ⟨((β r : 𝒪[M]) : M), hβ_rootE r⟩
  have hφMap_inj : Function.Injective φMap := fun r₁ r₂ h12 ↦
    hβ_inj (Subtype.ext (congrArg (Subtype.val : fE.rootSet M → M) h12))
  -- Compare cardinalities to deduce `φMap` is bijective, `fE` splits in `M`, and `fE` is separable.
  have hhE_card : Nat.card (hE.rootSet M) = h.natDegree := by
    rw [← hh_mon.natDegree_map (algebraMap 𝒪[E] E), Nat.card_eq_fintype_card]
    convert Polynomial.card_rootSet_eq_natDegree (p := hE) hh_sep hh_split.splits
  have hfE_deg : fE.natDegree = h.natDegree := by rw [hf_mon.natDegree_map, hf_deg]
  have hfE_card_le : Nat.card (fE.rootSet M) ≤ h.natDegree := by
    rw [Nat.card_coe_set_eq, ← hfE_deg]
    exact Polynomial.ncard_rootSet_le fE M
  have hfE_card_ge : h.natDegree ≤ Nat.card (fE.rootSet M) :=
    hhE_card ▸ Nat.card_le_card_of_injective φMap hφMap_inj
  have hfE_card_eq : Nat.card (fE.rootSet M) = h.natDegree := le_antisymm hfE_card_le hfE_card_ge
  have hφMap_bij : Function.Bijective φMap :=
    (Nat.bijective_iff_injective_and_card φMap).mpr ⟨hφMap_inj, hhE_card.trans hfE_card_eq.symm⟩
  have hfM_toFinset : (fE.map (algebraMap E M)).roots.toFinset.card = Nat.card (fE.rootSet M) := by
    rw [Nat.card_coe_set_eq, rootSet_def, Set.ncard_coe_finset, aroots_def]
  have hfM_roots_ge : fE.natDegree ≤ (fE.map (algebraMap E M)).roots.card := by
    have h1 : (fE.map (algebraMap E M)).roots.toFinset.card ≤
        (fE.map (algebraMap E M)).roots.card :=
      Multiset.toFinset_card_le _
    omega
  have hfM_roots_eq : (fE.map (algebraMap E M)).roots.card = (fE.map (algebraMap E M)).natDegree :=
    le_antisymm (Polynomial.card_roots' _) (by rwa [(hf_mon.map _).natDegree_map])
  have hfE_splits : (fE.map (algebraMap E M)).Splits :=
    Polynomial.splits_iff_card_roots.mpr hfM_roots_eq
  have hfE_nodup : (fE.map (algebraMap E M)).roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, hfM_toFinset, hfE_card_eq, hfM_roots_eq,
      (hf_mon.map _).natDegree_map, hfE_deg]
  have hfE_sep : fE.Separable :=
    (Polynomial.nodup_aroots_iff_of_splits (hf_mon.map _).ne_zero hfE_splits).mp hfE_nodup
  -- Prove Galois equivariance of `φMap` via uniqueness of the Hensel lift in each ball.
  have hφ_equiv : ∀ (σ : M ≃ₐ[E] M) (r r' : hE.rootSet M),
      (r' : M) = σ (r : M) → (φMap r' : M) = σ (φMap r : M) := by
    intro σ r r' hrr'
    have hlift_eq : liftRoot r' = σ.integerRingEquiv (liftRoot r) := by
      apply Subtype.ext
      simpa [liftRoot] using hrr'
    have hσβ_root : fM.IsRoot (σ.integerRingEquiv (β r)) := by
      rw [Polynomial.IsRoot]
      have hev : fM.eval (σ.integerRingEquiv (β r)) = σ.integerRingEquiv (fM.eval (β r)) := by
        have h1 : fM.eval (σ.integerRingEquiv (β r)) = aeval (σ.integerRingEquiv (β r)) f := by
          rw [aeval_def, eval₂_eq_eval_map]
        have h2 : fM.eval (β r) = aeval (β r) f := by
          rw [aeval_def, eval₂_eq_eval_map]
        rw [h1, h2, ← Polynomial.aeval_algHom_apply]
      rw [hev, (hβ_spec r).1.eq_zero, map_zero]
    have hσβ_dist : (B : ℕ∞) ≤ addVal 𝒪[M] (σ.integerRingEquiv (β r) - liftRoot r') := by
      rw [hlift_eq, ← map_sub, addVal_integerRingEquiv_eq]
      exact (hβ_spec r).2
    have hβeq : σ.integerRingEquiv (β r) = β r' := hβ_uniq r' _ ⟨hσβ_root, hσβ_dist⟩
    change ((β r' : 𝒪[M]) : M) = σ ((β r : 𝒪[M]) : M)
    rw [← hβeq, AlgEquiv.coe_integerRingEquiv_apply]
  -- Deduce `IsSplittingField E M fE` from Galois theory: any `σ ∈ Gal(M/E)` fixing `fE.rootSet M`
  -- fixes `hE.rootSet M` via `φMap`, hence `σ = 1`, so `E(fE.rootSet M) = M`.
  have hfE_adjoin : Algebra.adjoin E (fE.rootSet M) = ⊤ := by
    let F : IntermediateField E M := IntermediateField.adjoin E (fE.rootSet M)
    have hfix : F.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      rw [Subgroup.mem_bot]
      have hfix_h : ∀ r : hE.rootSet M, σ (r : M) = (r : M) := by
        intro r
        have hσr_mem : σ (r : M) ∈ hE.rootSet M := by
          rw [mem_rootSet_of_ne (hh_mon.map _).ne_zero]
          have hr : aeval (r : M) hE = 0 := aeval_eq_zero_of_mem_rootSet r.2
          have h1 := congrArg σ hr
          rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
          exact h1
        let r' : hE.rootSet M := ⟨σ (r : M), hσr_mem⟩
        have h1 : (φMap r' : M) = σ (φMap r : M) := hφ_equiv σ r r' rfl
        have h2 : σ (φMap r : M) = (φMap r : M) :=
          (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ (φMap r : M)
            (IntermediateField.subset_adjoin E _ (φMap r).2)
        have h3 : φMap r' = φMap r := Subtype.ext (h1.trans h2)
        exact congrArg Subtype.val (hφMap_inj h3)
      ext x
      have hx : x ∈ Algebra.adjoin E (hE.rootSet M) := by
        rw [hh_split.adjoin_rootSet]; trivial
      have hle : Algebra.adjoin E (hE.rootSet M) ≤
          AlgHom.equalizer (σ : M →ₐ[E] M) (AlgHom.id E M) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        exact hfix_h ⟨y, hy⟩
      exact hle hx
    have hF_top : F = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup F, hfix, IntermediateField.fixedField_bot]
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ ↦ (Algebra.IsIntegral.isIntegral y).isAlgebraic)]
    change F.toSubalgebra = ⊤
    rw [hF_top]
    rfl
  exact ⟨hfE_sep, ⟨hfE_splits, hfE_adjoin⟩, Equiv.ofBijective φMap hφMap_bij, hφ_equiv⟩

end LocalPerturbation

end TauCeti.Algebra
