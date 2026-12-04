module

public import PaperLib.NumberTheory.DiophantineApproximation.DyadicUnitEquation
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction

import PaperLib.NumberTheory.GaloisDeformation.DyadicInertiaBase
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.TorsionCriterion
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Dyadic Potential-Good-Reduction Inertia Criterion

This module proves the dyadic mod-`p` inertia `3`-divisibility criterion of Freitas and Siksek
(Lemma 3.6): if an elliptic curve `W` over a number field `K` has potential good reduction at a
dyadic prime `v ∈ NumberField.dyadicPrimes K`, then for every prime `p ≥ 3`,
`¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ ↔ 3 ∣ Nat.card (W.modPInertiaImage v p)`.

## Main results

- `PaperLib.NumberTheory.variableChange_pow_four_residue`
- `PaperLib.NumberTheory.divisionField_galois_eq_one_of_forall_point_fix`
- `PaperLib.NumberTheory.point_fix_of_order_three_inertia_residue_one`
- `PaperLib.NumberTheory.not_three_dvd_ord_of_three_dvd_inertia`
- `PaperLib.NumberTheory.three_dvd_inertia_iff_of_dyadic`

## References

- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), no. 8, 1395–1415, Lemma 3.6.
- A. Kraus, *Sur le défaut de semi-stabilité des courbes elliptiques à réduction additive*,
  Manuscripta Math. 69 (1990), no. 4, 353–385.
-/

public section

universe u

open scoped NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace PaperLib.NumberTheory

section PointCastHelpers

private lemma cast_point_zero {L : Type*} [Field L] {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂) :
    cast (congrArg (fun E : WeierstrassCurve L ↦ E.toAffine.Point) hE)
      (0 : E₁.toAffine.Point) = (0 : E₂.toAffine.Point) := by
  subst hE; rfl

private lemma cast_point_some {L : Type*} [Field L] {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂)
    {x y : L} (h₁ : E₁.toAffine.Nonsingular x y) (h₂ : E₂.toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve L ↦ E.toAffine.Point) hE)
      (WeierstrassCurve.Affine.Point.some x y h₁) =
      WeierstrassCurve.Affine.Point.some x y h₂ := by
  subst hE; rfl

private noncomputable def castPointAddEquiv {L : Type*} [Field L] [DecidableEq L]
    {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂) :
    E₁.toAffine.Point ≃+ E₂.toAffine.Point :=
  AddEquiv.mk (Equiv.cast (congrArg (fun E : WeierstrassCurve L ↦ E.toAffine.Point) hE))
    (by intro x y; subst hE; rfl)

private lemma nonsingular_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) {f : R →+* S} (hf : Function.Injective f) {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    (W.map f).toAffine.Nonsingular (f x) (f y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · have := congrArg f h.1
    simpa [WeierstrassCurve.Affine.equation_iff] using this
  · rcases h.2 with h1 | h1
    · left; intro he; apply h1; apply hf
      simpa [map_add, map_mul, map_pow, map_ofNat] using he
    · right; intro he; apply h1; apply hf
      simpa [map_neg, map_sub, map_add, map_mul] using he

private lemma nonsingular_map_iff_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) {f : R →+* S} (hf : Function.Injective f) {x y : R} :
    (W.map f).toAffine.Nonsingular (f x) (f y) ↔ W.toAffine.Nonsingular x y := by
  refine ⟨fun h ↦ ?_, nonsingular_map_of_injective W hf⟩
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff] at h ⊢
  refine ⟨hf ?_, ?_⟩
  · simpa [WeierstrassCurve.Affine.equation_iff] using h.1
  · rcases h.2 with h1 | h1
    · left; intro he; apply h1; simpa [map_add, map_mul, map_pow, map_ofNat] using congrArg f he
    · right; intro he; apply h1; simpa [map_neg, map_sub, map_add, map_mul] using congrArg f he

end PointCastHelpers

section CharacteristicTwoAutomorphism

/-- Over a field `k` of characteristic `2`, any self-transformation `D_red • W_red = W_red` with
`D_red.u = 1` induces a point automorphism `ψ` satisfying `ψ^4 = id`. -/
theorem variableChange_pow_four_residue
    {k : Type*} [Field k] (h2 : (2 : k) = 0)
    (W_red : WeierstrassCurve k) (D_red : WeierstrassCurve.VariableChange k)
    (hDu : (D_red.u : k) = 1) (hDW : D_red • W_red = W_red) :
    let ψ : W_red.toAffine.Point → W_red.toAffine.Point := fun Q ↦
      WeierstrassCurve.Affine.Point.equivVariableChange W_red D_red
        (cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hDW.symm) Q)
    (∀ Q : W_red.toAffine.Point, ψ (ψ (ψ (ψ Q))) = Q) ∧
    (ψ 0 = 0) ∧
    (∀ (x y : k) (hxy : W_red.toAffine.Nonsingular x y),
      ∃ hxy', ψ (WeierstrassCurve.Affine.Point.some x y hxy) =
        WeierstrassCurve.Affine.Point.some (x + D_red.r) (y + D_red.s * x + D_red.t) hxy') := by
  intro ψ
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    rw [cast_point_zero hDW.symm, WeierstrassCurve.Affine.Point.equivVariableChange_zero]
  have hstep : ∀ (x y : k) (hxy : W_red.toAffine.Nonsingular x y),
      ∃ hxy', ψ (WeierstrassCurve.Affine.Point.some x y hxy) =
        WeierstrassCurve.Affine.Point.some (x + D_red.r)
          (y + D_red.s * x + D_red.t) hxy' := by
    intro x y hxy
    have hxy1 : (D_red • W_red).toAffine.Nonsingular x y := by rw [hDW]; exact hxy
    have hev := WeierstrassCurve.Affine.Point.equivVariableChange_some W_red D_red hxy1
    have hcast := cast_point_some hDW.symm hxy hxy1
    change ∃ hxy', WeierstrassCurve.Affine.Point.equivVariableChange W_red D_red
      (cast _ (WeierstrassCurve.Affine.Point.some x y hxy)) = _
    rw [hcast]
    set Q' := WeierstrassCurve.Affine.Point.equivVariableChange W_red D_red
      (WeierstrassCurve.Affine.Point.some x y hxy1)
    cases hQ' : Q' with
    | zero =>
        rw [hQ'] at hev
        exact False.elim (by simp at hev)
    | some a' b' h' =>
        rw [hQ', WeierstrassCurve.Affine.Point.some.injEq] at hev
        have ha' : a' = x + D_red.r := by simp only [hev.1, hDu, one_pow, one_mul]
        have hb' : b' = y + D_red.s * x + D_red.t := by simp only [hev.2, hDu, one_pow, one_mul]
        subst ha'; subst hb'
        exact ⟨h', rfl⟩
  refine ⟨fun Q ↦ ?_, hψ0, hstep⟩
  cases hQ : Q with
  | zero =>
      change ψ (ψ (ψ (ψ 0))) = 0
      rw [hψ0, hψ0, hψ0, hψ0]
  | some a b hab =>
      obtain ⟨h1, hs1⟩ := hstep a b hab
      obtain ⟨h2', hs2⟩ := hstep (a + D_red.r) (b + D_red.s * a + D_red.t) h1
      obtain ⟨h3, hs3⟩ := hstep (a + D_red.r + D_red.r)
        (b + D_red.s * a + D_red.t + D_red.s * (a + D_red.r) + D_red.t) h2'
      obtain ⟨h4, hs4⟩ := hstep _ _ h3
      rw [hs1, hs2, hs3, hs4, WeierstrassCurve.Affine.Point.some.injEq]
      have hadd_self : ∀ z : k, z + z = 0 := fun z ↦ by
        have := congrArg (· * z) h2; simpa [two_mul] using this
      have hx2 : a + D_red.r + D_red.r = a := by
        calc a + D_red.r + D_red.r = a + (D_red.r + D_red.r) := by ring
          _ = a := by rw [hadd_self D_red.r, add_zero]
      constructor
      · calc a + D_red.r + D_red.r + D_red.r + D_red.r
            = (a + D_red.r + D_red.r) + (D_red.r + D_red.r) := by ring
          _ = a := by rw [hx2, hadd_self D_red.r, add_zero]
      · rw [hx2]
        have ht2 : D_red.t + D_red.t = 0 := hadd_self D_red.t
        have hsr : D_red.s * D_red.r + D_red.s * D_red.r = 0 := hadd_self _
        have hsa : D_red.s * a + D_red.s * a = 0 := hadd_self _
        calc b + D_red.s * a + D_red.t + D_red.s * (a + D_red.r) + D_red.t +
              D_red.s * a + D_red.t + D_red.s * (a + D_red.r) + D_red.t
            = b + (D_red.s * a + D_red.s * a) + (D_red.s * a + D_red.s * a) +
                (D_red.s * D_red.r + D_red.s * D_red.r) +
                (D_red.t + D_red.t) + (D_red.t + D_red.t) := by ring
          _ = b := by rw [hsa, hsr, ht2]; ring

/-- If an element `τ'` of `Gal((Wv.divisionField p)/Kv)` fixes every `p`-torsion point over the
`p`-division field, then `τ' = 1`. -/
theorem divisionField_galois_eq_one_of_forall_point_fix
    {Kv : Type u} [Field Kv] (Wv : WeierstrassCurve Kv) (p : ℕ)
    [DecidableEq ↥(Wv.divisionField p)]
    (τ' : Gal(↥(Wv.divisionField p)/Kv))
    (hfix_pt : ∀ Q : (Wv.baseChange ↥(Wv.divisionField p)).toAffine.Point, p • Q = 0 →
      WeierstrassCurve.Affine.Point.map τ'.toAlgHom Q = Q) :
    τ' = 1 := by
  classical
  let L := Wv.divisionField p
  let fixL : IntermediateField Kv ↥L := IntermediateField.fixedField (Subgroup.zpowers τ')
  have hmem_of_fix : ∀ x (hx : x ∈ L), τ' ⟨x, hx⟩ = ⟨x, hx⟩ → x ∈ fixL.map L.val := by
    intro x hx hτx
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    intro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
    change g ⟨x, hx⟩ = ⟨x, hx⟩
    rw [← hk]
    clear hk hg g
    change (τ' ^ k) ⟨x, hx⟩ = ⟨x, hx⟩
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hτx, ih]
    | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
        have h2 := congrArg τ'.symm hτx
        rw [τ'.symm_apply_apply] at h2
        have h3 : (τ' ^ (-↑k : ℤ)) (τ'.symm ⟨x, hx⟩) = ⟨x, hx⟩ := by rw [← h2]; exact ih
        exact h3
  have hbc_L : (Wv.baseChange ↥L).map L.val.toRingHom = Wv.baseChange (SeparableClosure Kv) := by
    change (Wv.map _).map _ = Wv.map _
    rw [WeierstrassCurve.map_map]; rfl
  have hns_lift : ∀ {x y : SeparableClosure Kv} (hx : x ∈ L) (hy : y ∈ L),
      (Wv.baseChange (SeparableClosure Kv)).toAffine.Nonsingular x y →
      (Wv.baseChange ↥L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    rw [← hbc_L] at hxy
    exact (nonsingular_map_iff_of_injective (Wv.baseChange ↥L) L.val.injective).mp hxy
  have hlift_tor : ∀ {Q : (Wv.baseChange (SeparableClosure Kv)).toAffine.Point}
      (_hQ : Q ∈ AddSubgroup.torsionBy
        (Wv.baseChange (SeparableClosure Kv)).toAffine.Point (p : ℤ))
      {x y : SeparableClosure Kv}
      {hxy : (Wv.baseChange (SeparableClosure Kv)).toAffine.Nonsingular x y}
      (_hQ_eq : Q = WeierstrassCurve.Affine.Point.some x y hxy)
      (hx : x ∈ L) (hy : y ∈ L)
      (hxy_L : (Wv.baseChange ↥L).toAffine.Nonsingular (⟨x, hx⟩ : ↥L) (⟨y, hy⟩ : ↥L)),
      p • WeierstrassCurve.Affine.Point.some (⟨x, hx⟩ : ↥L) (⟨y, hy⟩ : ↥L) hxy_L = 0 := by
    intro Q hQ x y hxy hQ_eq hx hy hxy_L
    apply WeierstrassCurve.Affine.Point.map_injective L.val
    rw [map_nsmul, WeierstrassCurve.Affine.Point.map_some, map_zero]
    have hQ_tor : p • Q = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hQ
    rw [← hQ_tor, hQ_eq]; rfl
  have hfix_coords : ∀ Q ∈ AddSubgroup.torsionBy
      (Wv.baseChange (SeparableClosure Kv)).toAffine.Point (p : ℤ),
      Q.xCoord ∈ fixL.map L.val ∧ Q.yCoord ∈ fixL.map L.val := by
    intro Q hQ
    have hx : Q.xCoord ∈ L := WeierstrassCurve.xCoord_mem_divisionField hQ
    have hy : Q.yCoord ∈ L := WeierstrassCurve.yCoord_mem_divisionField hQ
    cases hQ_eq : Q with
    | zero =>
        rw [show (WeierstrassCurve.Affine.Point.zero : _) = 0 from rfl,
          WeierstrassCurve.Affine.Point.xCoord_zero,
          WeierstrassCurve.Affine.Point.yCoord_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    | some x y hxy =>
        have hx' : x ∈ L := by simpa [hQ_eq] using hx
        have hy' : y ∈ L := by simpa [hQ_eq] using hy
        have hxy_L := hns_lift hx' hy' hxy
        let Q_L : (Wv.baseChange ↥L).toAffine.Point :=
          WeierstrassCurve.Affine.Point.some _ _ hxy_L
        have hfix_L := hfix_pt Q_L (hlift_tor hQ hQ_eq hx' hy' hxy_L)
        have hx_fix : τ' ⟨x, hx'⟩ = ⟨x, hx'⟩ := by
          have := congrArg WeierstrassCurve.Affine.Point.xCoord hfix_L
          simpa [Q_L] using this
        have hy_fix : τ' ⟨y, hy'⟩ = ⟨y, hy'⟩ := by
          have := congrArg WeierstrassCurve.Affine.Point.yCoord hfix_L
          simpa [Q_L] using this
        rw [WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some]
        exact ⟨hmem_of_fix x hx' hx_fix, hmem_of_fix y hy' hy_fix⟩
  have hle : L ≤ fixL.map L.val := by
    change Wv.divisionField p ≤ fixL.map L.val
    conv_lhs => rw [WeierstrassCurve.divisionField_def]
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
    · exact (hfix_coords Q hQ).1
    · exact (hfix_coords Q hQ).2
  apply AlgEquiv.ext
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
  subst hy_eq
  exact hy ⟨τ', Subgroup.mem_zpowers τ'⟩

private lemma algEquiv_galois_eq_one_of_forall_point_fix
    {Kv M : Type u} [Field Kv] [Field M] [Algebra Kv M] [DecidableEq M]
    (Wv : WeierstrassCurve Kv) (p : ℕ)
    (eM : Wv.divisionField p ≃ₐ[Kv] M) (τ : Gal(M/Kv))
    (hfix : ∀ Q : (Wv.baseChange M).toAffine.Point, p • Q = 0 →
      WeierstrassCurve.Affine.Point.map τ.toAlgHom Q = Q) :
    τ = 1 := by
  classical
  let L := Wv.divisionField p
  let τ' : Gal(↥L/Kv) := (eM.trans τ).trans eM.symm
  have halg : eM.toAlgHom.comp τ'.toAlgHom = τ.toAlgHom.comp eM.toAlgHom := by
    ext x; dsimp [τ']; simp
  have hfix_pt : ∀ Q : (Wv.baseChange ↥L).toAffine.Point, p • Q = 0 →
      WeierstrassCurve.Affine.Point.map τ'.toAlgHom Q = Q := by
    intro Q hQ
    let Q_M := WeierstrassCurve.Affine.Point.map eM.toAlgHom Q
    have hQ_M : p • Q_M = 0 := by dsimp [Q_M]; rw [← map_nsmul, hQ, map_zero]
    have hcomm : WeierstrassCurve.Affine.Point.map eM.toAlgHom
        (WeierstrassCurve.Affine.Point.map τ'.toAlgHom Q) =
        WeierstrassCurve.Affine.Point.map τ.toAlgHom Q_M := by
      dsimp [Q_M]
      rw [WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map, halg]
    rw [hfix Q_M hQ_M] at hcomm
    dsimp [Q_M] at hcomm
    exact WeierstrassCurve.Affine.Point.map_injective eM.toAlgHom hcomm
  have hτ'_eq1 := divisionField_galois_eq_one_of_forall_point_fix Wv p τ' hfix_pt
  ext x
  have := congrArg (fun g : Gal(↥L/Kv) ↦ eM (g (eM.symm x))) hτ'_eq1
  simpa [τ'] using this

private lemma divisionFieldAlg_eq_one_of_forall_point_fix
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    [DecidableEq ↥(divisionFieldAlg W v p)]
    (τ : Gal(↥(divisionFieldAlg W v p)/v.adicCompletion K))
    (hfix : ∀ Q : ((W.baseChange (v.adicCompletion K)).baseChange
        ↥(divisionFieldAlg W v p)).toAffine.Point,
      p • Q = 0 → WeierstrassCurve.Affine.Point.map τ.toAlgHom Q = Q) :
    τ = 1 := by
  classical
  exact algEquiv_galois_eq_one_of_forall_point_fix (W.baseChange (v.adicCompletion K)) p
    (divisionFieldAlgEquiv W v p) τ hfix

/-- If a local-field automorphism `τ ∈ Gal(M / Kv)` of order dividing `3` acts trivially on the
residue field of `M` (which has characteristic `2`), carries a good-reduction model `W₀` via
`C • Wv_M = W₀`, and satisfies `τ(C.u) / C.u ≡ 1 (mod m_M)`, then `τ` fixes every `p`-torsion
point of `Wv(M)` for any prime `p` not in `m_M`. -/
theorem point_fix_of_order_three_inertia_residue_one
    {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv]
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra Kv M] [ValuativeExtension Kv M] [Module.Finite Kv M] [DecidableEq M]
    (h2_M : (2 : ↥(ValuativeRel.valuation M).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation M).integer)
    {p : ℕ} (hp_not_mem : (p : ↥(ValuativeRel.valuation M).integer) ∉
      (IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation M).integer).asIdeal)
    (τ : Gal(M/Kv)) (hτ_pow3 : τ ^ 3 = 1)
    (hτ_res : ∀ a : ↥(ValuativeRel.valuation M).integer,
      IsLocalRing.residue _ (AlgEquiv.integerRingEquiv τ a) = IsLocalRing.residue _ a)
    {Wv : WeierstrassCurve Kv}
    {C : WeierstrassCurve.VariableChange M} {W₀ : WeierstrassCurve M}
    (hC : C • (Wv.baseChange M) = W₀)
    (hgood : WeierstrassCurve.HasGoodReduction ↥(ValuativeRel.valuation M).integer W₀)
    {hτ_ratio_mem : τ (C.u : M) * (C.u : M)⁻¹ - 1 ∈ (ValuativeRel.valuation M).integer}
    (hτ_ratio_sub : (⟨τ (C.u : M) * (C.u : M)⁻¹ - 1, hτ_ratio_mem⟩ :
        ↥(ValuativeRel.valuation M).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation M).integer) :
    ∀ Q : (Wv.baseChange M).toAffine.Point, p • Q = 0 →
      WeierstrassCurve.Affine.Point.map τ.toAlgHom Q = Q := by
  classical
  let WM := Wv.baseChange M
  let D : WeierstrassCurve.VariableChange M := C.map τ.toRingHom * C⁻¹
  have hWM_map : WM.map τ.toRingHom = WM := WeierstrassCurve.map_baseChange Wv τ.toAlgHom
  have hW₀_map : W₀.map τ.toRingHom = D • W₀ := by
    calc W₀.map τ.toRingHom = (C • WM).map τ.toRingHom := by rw [← hC]
      _ = C.map τ.toRingHom • WM.map τ.toRingHom :=
          (WeierstrassCurve.map_variableChange WM C τ.toRingHom).symm
      _ = C.map τ.toRingHom • WM := by rw [hWM_map]
      _ = (D * C) • WM := by dsimp [D]; rw [inv_mul_cancel_right]
      _ = D • (C • WM) := by rw [mul_smul]
      _ = D • W₀ := by rw [hC]
  have hτ_int_mem : ∀ x ∈ (ValuativeRel.valuation M).integer,
      τ x ∈ (ValuativeRel.valuation M).integer := by
    intro x hx
    have hprop := (AlgEquiv.integerRingEquiv τ ⟨x, hx⟩).2
    have happ := congrArg Subtype.val (AlgEquiv.integerRingEquiv_apply τ ⟨x, hx⟩)
    change _ = τ x at happ; rwa [← happ]
  have hW₀_int : WeierstrassCurve.IsIntegral ↥(ValuativeRel.valuation M).integer W₀ := by
    have := hgood.toIsMinimal.val_Δ_maximal.1; simpa only [one_smul] using this
  have hW₀_map_int :
      WeierstrassCurve.IsIntegral ↥(ValuativeRel.valuation M).integer (W₀.map τ.toRingHom) := by
    rw [WeierstrassCurve.isIntegral_iff]
    obtain ⟨W_int, hW_int⟩ := (WeierstrassCurve.isIntegral_iff _ W₀).mp hW₀_int
    let τ_int : ↥(ValuativeRel.valuation M).integer →+*
        ↥(ValuativeRel.valuation M).integer := (AlgEquiv.integerRingEquiv τ).toRingHom
    refine ⟨W_int.map τ_int, ?_⟩
    rw [hW_int]
    change (W_int.map (algebraMap _ M)).map τ.toRingHom = (W_int.map τ_int).map (algebraMap _ M)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1; ext a; exact (congrArg Subtype.val (AlgEquiv.integerRingEquiv_apply τ a)).symm
  have hΔ_val : (IsDiscreteValuationRing.maximalIdeal
      ↥(ValuativeRel.valuation M).integer).valuation M W₀.Δ = 1 := hgood.goodReduction
  have hΔ_min_ne : W₀.Δ ≠ 0 := hgood.isElliptic.isUnit.ne_zero
  let u_M := IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation M).integer
  let v_M := u_M.valuation M
  let S_M := v_M.valuationSubring
  have hS_eq : S_M.toSubring = (ValuativeRel.valuation M).integer :=
    valuationSubring_maximalIdeal_eq_integer M
  have hW₀_map_val : v_M (W₀.map τ.toRingHom).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    have hΔ_mem1 : τ W₀.Δ ∈ (ValuativeRel.valuation M).integer := by
      apply hτ_int_mem; rw [← hS_eq]; change W₀.Δ ∈ S_M
      rw [Valuation.mem_valuationSubring_iff]; exact le_of_eq hΔ_val
    have hΔ_mem2 : (τ W₀.Δ)⁻¹ ∈ (ValuativeRel.valuation M).integer := by
      rw [← map_inv₀]; apply hτ_int_mem; rw [← hS_eq]; change W₀.Δ⁻¹ ∈ S_M
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, hΔ_val, inv_one]
    have h1 : v_M (τ W₀.Δ) ≤ 1 := by
      rw [← Valuation.mem_valuationSubring_iff, ← ValuationSubring.mem_toSubring,
        hS_eq]; exact hΔ_mem1
    have h2 : (v_M (τ W₀.Δ))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← Valuation.mem_valuationSubring_iff, ← ValuationSubring.mem_toSubring, hS_eq]
      exact hΔ_mem2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr (v_M.ne_zero_iff.mpr
      (by simp [hΔ_min_ne])))).mp h2)
  have hW₀_map_min :
      WeierstrassCurve.IsMinimal ↥(ValuativeRel.valuation M).integer (W₀.map τ.toRingHom) :=
    WeierstrassCurve.isMinimal_of_valuation_Δ_eq_one
      ↥(ValuativeRel.valuation M).integer (W₀.map τ.toRingHom) hW₀_map_val
  have hW₀_ell : W₀.IsElliptic := hgood.isElliptic
  have hW₀_min : WeierstrassCurve.IsMinimal ↥(ValuativeRel.valuation M).integer W₀ :=
    hgood.toIsMinimal
  obtain ⟨D_int, hD_base, hD_int_eq⟩ :=
    WeierstrassCurve.VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul
      ↥(ValuativeRel.valuation M).integer D hW₀_map.symm
  have hD_u_eq : ((D_int.u : ↥(ValuativeRel.valuation M).integer) : M) =
      τ (C.u : M) * (C.u : M)⁻¹ := by
    have h1 := congrArg (fun E : WeierstrassCurve.VariableChange M ↦ (E.u : M)) hD_base
    change ((D_int.map (algebraMap _ M)).u : M) = (D.u : M) at h1
    rw [WeierstrassCurve.VariableChange.map_u] at h1
    change ((D_int.u : ↥(ValuativeRel.valuation M).integer) : M) = (D.u : M) at h1
    simpa [D] using h1
  have hD_u_res : IsLocalRing.residue ↥(ValuativeRel.valuation M).integer
      (D_int.u : ↥(ValuativeRel.valuation M).integer) = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue ↥(ValuativeRel.valuation M).integer),
      ← map_sub, IsLocalRing.residue_eq_zero_iff]
    convert hτ_ratio_sub using 1; ext; simp [hD_u_eq]
  let eS : ↥(ValuativeRel.valuation M).integer ≃+* ↥S_M := RingEquiv.subringCongr hS_eq.symm
  have hcoeS : (algebraMap ↥S_M M).comp eS.toRingHom = algebraMap _ M := rfl
  have hW₀_S_int : WeierstrassCurve.IsIntegral ↥S_M W₀ := by
    rw [WeierstrassCurve.isIntegral_iff]
    obtain ⟨W_int, hW_int⟩ := (WeierstrassCurve.isIntegral_iff _ W₀).mp hW₀_int
    refine ⟨W_int.map eS.toRingHom, ?_⟩
    rw [hW_int]
    change W_int.map (algebraMap _ M) = (W_int.map eS.toRingHom).map (algebraMap _ M)
    rw [WeierstrassCurve.map_map, hcoeS]
  have hW₀_S_ell : (WeierstrassCurve.integralModel ↥S_M W₀).IsElliptic := by
    have : WeierstrassCurve.IsIntegral ↥(ValuativeRel.valuation M).integer W₀ := hW₀_int
    have h1 : WeierstrassCurve.integralModel ↥S_M W₀ =
        (WeierstrassCurve.integralModel ↥(ValuativeRel.valuation M).integer W₀).map
          eS.toRingHom := by
      apply WeierstrassCurve.integralModel_eq_of_baseChange_eq
      change ((WeierstrassCurve.integralModel _ W₀).map eS.toRingHom).map (algebraMap _ M) = W₀
      rw [WeierstrassCurve.map_map, hcoeS]
      exact WeierstrassCurve.baseChange_integralModel_eq
        ↥(ValuativeRel.valuation M).integer W₀
    rw [h1]
    have hunit : IsUnit (WeierstrassCurve.integralModel
        ↥(ValuativeRel.valuation M).integer W₀).Δ :=
      (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ _ W₀).mp hgood
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact hunit.map eS.toRingHom⟩
  let D_S : WeierstrassCurve.VariableChange ↥S_M := D_int.map eS.toRingHom
  let kS := IsLocalRing.ResidueField ↥S_M
  let _ : DecidableEq kS := Classical.typeDecidableEq _
  let resS : ↥S_M →+* kS := IsLocalRing.residue ↥S_M
  let W_red := (WeierstrassCurve.integralModel ↥S_M W₀).map resS
  let D_red : WeierstrassCurve.VariableChange kS := D_S.map resS
  have hW_red_ell : W_red.IsElliptic := ⟨by
    rw [WeierstrassCurve.map_Δ]; exact hW₀_S_ell.isUnit.map resS⟩
  have hD_red_u : (D_red.u : kS) = 1 := by
    change resS (eS (D_int.u : ↥(ValuativeRel.valuation M).integer)) = 1
    have hcomp : IsLocalRing.ResidueField.mapEquiv eS
        (IsLocalRing.residue _ (D_int.u : ↥(ValuativeRel.valuation M).integer)) =
        resS (eS (D_int.u : ↥(ValuativeRel.valuation M).integer)) := rfl
    rw [← hcomp, hD_u_res, map_one]
  have h2_kS : (2 : kS) = 0 := by
    have h2S : (2 : ↥S_M) ∈ IsLocalRing.maximalIdeal ↥S_M := by
      rw [← map_ofNat eS 2, IsLocalRing.mem_maximalIdeal]
      rintro ⟨u, hu⟩; rw [IsLocalRing.mem_maximalIdeal] at h2_M
      apply h2_M
      refine ⟨⟨eS.symm u.1, eS.symm u.2, ?_, ?_⟩, ?_⟩
      · rw [← map_mul, u.3, map_one]
      · rw [← map_mul, u.4, map_one]
      · apply eS.injective; simpa using hu
    exact (map_ofNat resS 2).symm.trans ((IsLocalRing.residue_eq_zero_iff _).mpr h2S)
  have hW₀_map_S_int : WeierstrassCurve.IsIntegral ↥S_M (W₀.map τ.toRingHom) := by
    rw [WeierstrassCurve.isIntegral_iff]
    obtain ⟨W_int, hW_int⟩ :=
      (WeierstrassCurve.isIntegral_iff _ (W₀.map τ.toRingHom)).mp hW₀_map_int
    refine ⟨W_int.map eS.toRingHom, ?_⟩
    rw [hW_int]
    change W_int.map (algebraMap _ M) = (W_int.map eS.toRingHom).map (algebraMap _ M)
    rw [WeierstrassCurve.map_map, hcoeS]
  have hD_red_W : D_red • W_red = W_red := by
    have h1 : D_S • WeierstrassCurve.integralModel ↥S_M W₀ =
        WeierstrassCurve.integralModel ↥S_M (W₀.map τ.toRingHom) := by
      have hlhs : WeierstrassCurve.integralModel ↥S_M W₀ =
          (WeierstrassCurve.integralModel ↥(ValuativeRel.valuation M).integer W₀).map
            eS.toRingHom := by
        apply WeierstrassCurve.integralModel_eq_of_baseChange_eq
        change ((WeierstrassCurve.integralModel _ W₀).map eS.toRingHom).map (algebraMap _ M) = W₀
        rw [WeierstrassCurve.map_map, hcoeS]
        exact WeierstrassCurve.baseChange_integralModel_eq
          ↥(ValuativeRel.valuation M).integer W₀
      have hrhs : WeierstrassCurve.integralModel ↥S_M (W₀.map τ.toRingHom) =
          (WeierstrassCurve.integralModel ↥(ValuativeRel.valuation M).integer
            (W₀.map τ.toRingHom)).map eS.toRingHom := by
        apply WeierstrassCurve.integralModel_eq_of_baseChange_eq
        change ((WeierstrassCurve.integralModel _ _).map eS.toRingHom).map (algebraMap _ M) = _
        rw [WeierstrassCurve.map_map, hcoeS]
        exact WeierstrassCurve.baseChange_integralModel_eq
          ↥(ValuativeRel.valuation M).integer (W₀.map τ.toRingHom)
      rw [hlhs, hrhs, ← hD_int_eq]; exact WeierstrassCurve.map_variableChange _ D_int eS.toRingHom
    have h2 : (WeierstrassCurve.integralModel ↥S_M (W₀.map τ.toRingHom)).map resS = W_red := by
      let τ_int : ↥(ValuativeRel.valuation M).integer →+*
          ↥(ValuativeRel.valuation M).integer := (AlgEquiv.integerRingEquiv τ).toRingHom
      let τ_S : ↥S_M →+* ↥S_M := (eS.toRingHom.comp τ_int).comp eS.symm.toRingHom
      have h_int_map : WeierstrassCurve.integralModel ↥S_M (W₀.map τ.toRingHom) =
          (WeierstrassCurve.integralModel ↥S_M W₀).map τ_S := by
        apply WeierstrassCurve.integralModel_eq_of_baseChange_eq
        change ((WeierstrassCurve.integralModel ↥S_M W₀).map τ_S).map (algebraMap _ M) = _
        rw [WeierstrassCurve.map_map]
        have hcomp : (algebraMap ↥S_M M).comp τ_S = τ.toRingHom.comp (algebraMap ↥S_M M) := by
          ext a; exact congrArg Subtype.val (AlgEquiv.integerRingEquiv_apply τ (eS.symm a))
        rw [hcomp, ← WeierstrassCurve.map_map]
        change ((WeierstrassCurve.integralModel ↥S_M W₀).baseChange M).map τ.toRingHom =
          W₀.map τ.toRingHom
        rw [WeierstrassCurve.baseChange_integralModel_eq]
      rw [h_int_map, WeierstrassCurve.map_map]
      have hcomp_res : resS.comp τ_S = resS := by
        ext a; exact congrArg (IsLocalRing.ResidueField.mapEquiv eS) (hτ_res (eS.symm a))
      rw [hcomp_res]
    calc D_red • W_red
        = (D_S • WeierstrassCurve.integralModel ↥S_M W₀).map resS :=
          WeierstrassCurve.map_variableChange _ D_S resS
      _ = (WeierstrassCurve.integralModel ↥S_M (W₀.map τ.toRingHom)).map resS := by rw [h1]
      _ = W_red := h2
  obtain ⟨hψ4, hψ0, hψ_step⟩ := variableChange_pow_four_residue h2_kS W_red D_red hD_red_u hD_red_W
  let ψ : W_red.toAffine.Point → W_red.toAffine.Point := fun Q ↦
    WeierstrassCurve.Affine.Point.equivVariableChange W_red D_red
      (cast (congrArg (fun E : WeierstrassCurve kS ↦ E.toAffine.Point) hD_red_W.symm) Q)
  let eC : WM.toAffine.Point ≃+ W₀.toAffine.Point :=
    (WeierstrassCurve.Affine.Point.addEquivVariableChange WM C).symm.trans (castPointAddEquiv hC)
  let f : W₀.toAffine.Point →+ W₀.toAffine.Point :=
    eC.toAddMonoidHom.comp ((WeierstrassCurve.Affine.Point.map τ.toAlgHom).comp
      eC.symm.toAddMonoidHom)
  have hf3 : ∀ P : W₀.toAffine.Point, f (f (f P)) = P := by
    intro P; dsimp [f]; simp only [AddEquiv.symm_apply_apply]
    have hmap3 : ∀ Q : WM.toAffine.Point,
        WeierstrassCurve.Affine.Point.map τ.toAlgHom
          (WeierstrassCurve.Affine.Point.map τ.toAlgHom
            (WeierstrassCurve.Affine.Point.map τ.toAlgHom Q)) = Q := by
      intro Q; rw [WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map]
      have hcomp : ((τ.toAlgHom.comp τ.toAlgHom).comp τ.toAlgHom) = AlgHom.id Kv M := by
        ext x; have : τ (τ (τ x)) = (τ ^ 3) x := rfl
        change τ (τ (τ x)) = x; rw [this, hτ_pow3]; rfl
      have hmap_id : ∀ R : WM.toAffine.Point,
          WeierstrassCurve.Affine.Point.map (AlgHom.id Kv M) R = R := fun R ↦ by cases R <;> rfl
      rw [hcomp, hmap_id]
    rw [hmap3, eC.apply_symm_apply]
  let red := WeierstrassCurve.Affine.Point.reductionHom v_M (W := W₀.toAffine)
  have hred_comm : ∀ P : W₀.toAffine.Point, (p : ℕ) • P = 0 → red (f P) = ψ (red P) := by
    intro P hP
    cases hP_eq : P with
    | zero =>
        change red (f 0) = ψ (red 0); rw [map_zero, map_zero]
        dsimp [ψ]; exact hψ0.symm
    | some x y hxy =>
        have hP_ne0 : P ≠ 0 := by rw [hP_eq]; simp
        have hval :=
          open WeierstrassCurve.Affine.Point in
          valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
            u_M hp_not_mem hP_ne0 hP
        rw [hP_eq, WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some] at hval
        have hx_mem : x ∈ S_M := hval.1; have hy_mem : y ∈ S_M := hval.2
        have hP_tor_f : (p : ℕ) • f P = 0 := by rw [← map_nsmul, hP, map_zero]
        have hfP_ne0 : f P ≠ 0 := by
          intro h0; have := congrArg (fun z ↦ f (f z)) h0
          rw [map_zero, map_zero, hf3] at this; exact hP_ne0 this
        cases hfP_eq : f P with
        | zero => exact False.elim (hfP_ne0 hfP_eq)
        | some x' y' hxy' =>
            have hfval :=
              open WeierstrassCurve.Affine.Point in
              valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
                u_M hp_not_mem hfP_ne0 hP_tor_f
            rw [hfP_eq, WeierstrassCurve.Affine.Point.xCoord_some,
              WeierstrassCurve.Affine.Point.yCoord_some] at hfval
            have hx'_mem : x' ∈ S_M := hfval.1; have hy'_mem : y' ∈ S_M := hfval.2
            have hxy_C : (C • WM).toAffine.Nonsingular x y := by rw [hC]; exact hxy
            have h1 : ∃ h₁, eC.symm P = WeierstrassCurve.Affine.Point.some
                (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) h₁ := by
              have hev1 := WeierstrassCurve.Affine.Point.equivVariableChange_some WM C hxy_C
              have hcast1 : eC.symm P = WeierstrassCurve.Affine.Point.equivVariableChange WM C
                  (WeierstrassCurve.Affine.Point.some x y hxy_C) := by
                dsimp [eC]
                change (WeierstrassCurve.Affine.Point.addEquivVariableChange WM C)
                  ((castPointAddEquiv hC).symm P) = _
                have heq1 : (castPointAddEquiv hC).symm P =
                    WeierstrassCurve.Affine.Point.some x y hxy_C := by
                  apply (castPointAddEquiv hC).injective
                  rw [(castPointAddEquiv hC).apply_symm_apply, hP_eq]
                  exact (cast_point_some hC hxy_C hxy).symm
                rw [heq1]
                exact congrFun (WeierstrassCurve.Affine.Point.coe_addEquivVariableChange WM C) _
              rw [hcast1]
              set Q₁ := WeierstrassCurve.Affine.Point.equivVariableChange WM C
                (WeierstrassCurve.Affine.Point.some x y hxy_C)
              cases hQ₁ : Q₁ with
              | zero => rw [hQ₁] at hev1; exact False.elim (by simp at hev1)
              | some a₁ b₁ h₁ =>
                  rw [hQ₁, WeierstrassCurve.Affine.Point.some.injEq] at hev1
                  obtain ⟨ha₁, hb₁⟩ := hev1; subst ha₁; subst hb₁; exact ⟨h₁, rfl⟩
            obtain ⟨h₁, hQ₁⟩ := h1
            have h1_map : WM.toAffine.Nonsingular (τ (C.u ^ 2 * x + C.r))
                (τ (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)) := by
              have hns := nonsingular_map_of_injective WM τ.toAlgHom.toRingHom.injective h₁
              convert hns using 1
              · exact hWM_map.symm
              · rfl
              · rfl
            have h3_eq : x' = C⁻¹.u ^ 2 * τ (C.u ^ 2 * x + C.r) + C⁻¹.r ∧
                y' = C⁻¹.u ^ 3 * τ (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
                  C⁻¹.u ^ 2 * C⁻¹.s * τ (C.u ^ 2 * x + C.r) + C⁻¹.t := by
              have hev2 := WeierstrassCurve.Affine.Point.equivVariableChange_symm_some WM C h1_map
              have hfP_c : eC (WeierstrassCurve.Affine.Point.map τ.toAlgHom (eC.symm P)) =
                  WeierstrassCurve.Affine.Point.some x' y' hxy' := hfP_eq
              rw [hQ₁, WeierstrassCurve.Affine.Point.map_some] at hfP_c
              have heC_eq : ∀ (Q : WM.toAffine.Point), eC Q =
                  cast (congrArg (fun E : WeierstrassCurve M ↦ E.toAffine.Point) hC)
                    ((WeierstrassCurve.Affine.Point.equivVariableChange WM C).symm Q) := by
                intro Q; dsimp [eC]
                have hsymm : (WeierstrassCurve.Affine.Point.addEquivVariableChange WM C).symm Q =
                    (WeierstrassCurve.Affine.Point.equivVariableChange WM C).symm Q := by
                  apply (WeierstrassCurve.Affine.Point.addEquivVariableChange WM C).injective
                  rw [AddEquiv.apply_symm_apply,
                    WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
                    Equiv.apply_symm_apply]
                change (castPointAddEquiv hC)
                  ((WeierstrassCurve.Affine.Point.addEquivVariableChange WM C).symm Q) = _
                rw [hsymm]; generalize hC = hE; subst hE; rfl
              rw [heC_eq] at hfP_c
              rw [show (WeierstrassCurve.Affine.Point.some (τ.toAlgHom (↑C.u ^ 2 * x + C.r))
                  (τ.toAlgHom (↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t)) _) =
                  WeierstrassCurve.Affine.Point.some (τ (↑C.u ^ 2 * x + C.r))
                    (τ (↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t)) h1_map from rfl,
                hev2] at hfP_c
              have hcast_eq : ∀ {E₁ E₂ : WeierstrassCurve M} (hE : E₁ = E₂)
                  {a₁ b₁ a₂ b₂ : M} {ha : E₁.toAffine.Nonsingular a₁ b₁}
                  {hb : E₂.toAffine.Nonsingular a₂ b₂},
                  cast (congrArg (fun E : WeierstrassCurve M ↦ E.toAffine.Point) hE)
                    (WeierstrassCurve.Affine.Point.some a₁ b₁ ha) =
                    WeierstrassCurve.Affine.Point.some a₂ b₂ hb → a₁ = a₂ ∧ b₁ = b₂ := by
                intro E₁ E₂ hE a₁ b₁ a₂ b₂ ha hb h; subst hE
                exact (WeierstrassCurve.Affine.Point.some.injEq ..).mp h
              have hres := hcast_eq hC hfP_c
              exact ⟨hres.1.symm, hres.2.symm⟩
            have hDu : (D.u : M) = τ (C.u : M) * (C⁻¹.u : M) := by
              simp [D, WeierstrassCurve.VariableChange.mul_def]
            have hDr : D.r = τ C.r * (C⁻¹.u : M) ^ 2 + C⁻¹.r := by
              simp [D, WeierstrassCurve.VariableChange.mul_def]
            have hDs : D.s = (C⁻¹.u : M) * τ C.s + C⁻¹.s := by
              simp [D, WeierstrassCurve.VariableChange.mul_def]
            have hDt : D.t = τ C.t * (C⁻¹.u : M) ^ 3 +
                τ C.r * C⁻¹.s * (C⁻¹.u : M) ^ 2 + C⁻¹.t := by
              simp [D, WeierstrassCurve.VariableChange.mul_def]
            have hx'_coord : x' = D.u ^ 2 * τ x + D.r := by
              rw [h3_eq.1, hDu, hDr]; simp only [map_add, map_mul, map_pow]; ring
            have hy'_coord : y' = D.u ^ 3 * τ y + D.u ^ 2 * D.s * τ x + D.t := by
              rw [h3_eq.2, hDu, hDs, hDt]; simp only [map_add, map_mul, map_pow]; ring
            have hns_red : ∀ (a b : ↥S_M) (_hab : W₀.toAffine.Nonsingular (a : M) (b : M)),
                W_red.toAffine.Nonsingular (resS a) (resS b) := by
              intro a b hab
              rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
                WeierstrassCurve.Affine.equation_iff]
              have heq := ((WeierstrassCurve.Affine.nonsingular_iff _ _).mp hab).1
              rw [WeierstrassCurve.Affine.equation_iff] at heq
              have heq_int : (WeierstrassCurve.integralModel ↥S_M W₀).toAffine.Equation a b := by
                rw [WeierstrassCurve.Affine.equation_iff]
                apply Subtype.val_injective
                have ha₁ : ((WeierstrassCurve.integralModel ↥S_M W₀).a₁ : M) = W₀.a₁ :=
                  WeierstrassCurve.integralModel_a₁_eq ↥S_M W₀
                have ha₂ : ((WeierstrassCurve.integralModel ↥S_M W₀).a₂ : M) = W₀.a₂ :=
                  WeierstrassCurve.integralModel_a₂_eq ↥S_M W₀
                have ha₃ : ((WeierstrassCurve.integralModel ↥S_M W₀).a₃ : M) = W₀.a₃ :=
                  WeierstrassCurve.integralModel_a₃_eq ↥S_M W₀
                have ha₄ : ((WeierstrassCurve.integralModel ↥S_M W₀).a₄ : M) = W₀.a₄ :=
                  WeierstrassCurve.integralModel_a₄_eq ↥S_M W₀
                have ha₆ : ((WeierstrassCurve.integralModel ↥S_M W₀).a₆ : M) = W₀.a₆ :=
                  WeierstrassCurve.integralModel_a₆_eq ↥S_M W₀
                simpa [ha₁, ha₂, ha₃, ha₄, ha₆] using heq
              rw [WeierstrassCurve.Affine.equation_iff] at heq_int
              simpa [W_red] using congrArg resS heq_int
            have hns1 := hns_red ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hxy
            have hns2 := hns_red ⟨x', hx'_mem⟩ ⟨y', hy'_mem⟩ hxy'
            have hredP : red P = WeierstrassCurve.Affine.Point.some
                (resS ⟨x, hx_mem⟩) (resS ⟨y, hy_mem⟩) hns1 := by
              rw [hP_eq]
              exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v_M hxy
                hval.1 hns1
            have hredfP : red (f P) = WeierstrassCurve.Affine.Point.some
                (resS ⟨x', hx'_mem⟩) (resS ⟨y', hy'_mem⟩) hns2 := by
              rw [hfP_eq]
              exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v_M hxy'
                hfval.1 hns2
            have hτ_res_S : ∀ z (hz : z ∈ S_M), τ z ∈ S_M ∧
                resS ⟨τ z, by
                  change τ z ∈ S_M.toSubring; rw [hS_eq]
                  exact hτ_int_mem z (by rw [← hS_eq]; exact hz)⟩ = resS ⟨z, hz⟩ := by
              intro z hz
              have hzm : z ∈ (ValuativeRel.valuation M).integer := by rw [← hS_eq]; exact hz
              have hτzm : τ z ∈ S_M := by
                change τ z ∈ S_M.toSubring; rw [hS_eq]; exact hτ_int_mem z hzm
              refine ⟨hτzm, ?_⟩
              have ha := congrArg (IsLocalRing.ResidueField.mapEquiv eS) (hτ_res ⟨z, hzm⟩)
              have hmap_res : ∀ a : ↥(ValuativeRel.valuation M).integer,
                  IsLocalRing.ResidueField.mapEquiv eS (IsLocalRing.residue _ a) = resS (eS a) :=
                fun _ ↦ rfl
              rw [hmap_res, hmap_res] at ha
              have heq_τ : eS (AlgEquiv.integerRingEquiv τ ⟨z, hzm⟩) = ⟨τ z, hτzm⟩ := by
                apply Subtype.ext
                change ((AlgEquiv.integerRingEquiv τ ⟨z, hzm⟩ :
                  ↥(ValuativeRel.valuation M).integer) : M) = τ z
                exact congrArg Subtype.val (AlgEquiv.integerRingEquiv_apply τ ⟨z, hzm⟩)
              have heq_z : eS ⟨z, hzm⟩ = ⟨z, hz⟩ := rfl
              rwa [heq_τ, heq_z] at ha
            have hxτ := hτ_res_S x hx_mem; have hyτ := hτ_res_S y hy_mem
            have hDuS : ((D_S.u : ↥S_M) : M) = (D.u : M) := by
              have h1 := congrArg (fun E : WeierstrassCurve.VariableChange M ↦ (E.u : M)) hD_base
              change ((D_int.u : ↥(ValuativeRel.valuation M).integer) : M) = (D.u : M) at h1
              rw [show D_S = D_int.map eS.toRingHom from rfl, WeierstrassCurve.VariableChange.map_u]
              exact h1
            have hDrS : (D_S.r : M) = D.r := by
              have h1 := congrArg (fun E : WeierstrassCurve.VariableChange M ↦ E.r) hD_base
              change (D_int.r : M) = D.r at h1; exact h1
            have hDsS : (D_S.s : M) = D.s := by
              have h1 := congrArg (fun E : WeierstrassCurve.VariableChange M ↦ E.s) hD_base
              change (D_int.s : M) = D.s at h1; exact h1
            have hDtS : (D_S.t : M) = D.t := by
              have h1 := congrArg (fun E : WeierstrassCurve.VariableChange M ↦ E.t) hD_base
              change (D_int.t : M) = D.t at h1; exact h1
            have hrx' : resS ⟨x', hx'_mem⟩ = resS ⟨x, hx_mem⟩ + D_red.r := by
              have heq_S : (⟨x', hx'_mem⟩ : ↥S_M) =
                  (D_S.u : ↥S_M) ^ 2 * ⟨τ x, hxτ.1⟩ + D_S.r := by
                ext; simp [hx'_coord, hDuS, hDrS]
              rw [heq_S, map_add, map_mul, map_pow]
              change (D_red.u : kS) ^ 2 * resS ⟨τ x, hxτ.1⟩ + D_red.r = _
              rw [hD_red_u, one_pow, one_mul, hxτ.2]
            have hry' : resS ⟨y', hy'_mem⟩ =
                resS ⟨y, hy_mem⟩ + D_red.s * resS ⟨x, hx_mem⟩ + D_red.t := by
              have heq_S : (⟨y', hy'_mem⟩ : ↥S_M) =
                  (D_S.u : ↥S_M) ^ 3 * ⟨τ y, hyτ.1⟩ +
                    (D_S.u : ↥S_M) ^ 2 * D_S.s * ⟨τ x, hxτ.1⟩ + D_S.t := by
                ext; simp [hy'_coord, hDuS, hDsS, hDtS]
              rw [heq_S, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow]
              change (D_red.u : kS) ^ 3 * resS ⟨τ y, hyτ.1⟩ +
                (D_red.u : kS) ^ 2 * D_red.s * resS ⟨τ x, hxτ.1⟩ + D_red.t = _
              rw [hD_red_u, one_pow, one_pow, one_mul, one_mul, hxτ.2, hyτ.2]
            obtain ⟨hxy'', hψ_eq⟩ := hψ_step (resS ⟨x, hx_mem⟩) (resS ⟨y, hy_mem⟩) hns1
            rw [← hredP] at hψ_eq
            rw [← hP_eq, hredfP]; dsimp [ψ] at hψ_eq ⊢
            rw [hψ_eq, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hrx', hry'⟩
  have hf_fix : ∀ P : W₀.toAffine.Point, (p : ℕ) • P = 0 → f P = P := by
    intro P hP
    have h3 : red (f (f (f P))) = ψ (ψ (ψ (red P))) := by
      have hP1 : (p : ℕ) • f P = 0 := by rw [← map_nsmul, hP, map_zero]
      have hP2 : (p : ℕ) • f (f P) = 0 := by rw [← map_nsmul, hP1, map_zero]
      rw [hred_comm _ hP2, hred_comm _ hP1, hred_comm _ hP]
    rw [hf3] at h3
    have hred_eq : red (f P) = red P := by
      rw [hred_comm P hP]; conv_lhs => rw [h3]; exact hψ4 (red P)
    have hdiff_red : red (f P - P) = 0 := by rw [map_sub, hred_eq, sub_self]
    have hdiff_tor : p • (f P - P) = 0 := by
      rw [smul_sub, ← map_nsmul, hP, map_zero, sub_self]
    exact sub_eq_zero.mp
      (WeierstrassCurve.Affine.Point.eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero
        u_M hp_not_mem hdiff_red hdiff_tor)
  intro Q hQ
  have heQ : p • eC Q = 0 := by rw [← map_nsmul, hQ, map_zero]
  have hfix := hf_fix (eC Q) heQ
  dsimp [f] at hfix; rw [eC.symm_apply_apply] at hfix
  exact eC.injective hfix

end CharacteristicTwoAutomorphism

section MainCriterion

/-- Reverse direction of the dyadic inertia criterion: if `W` has potential good reduction at a
dyadic prime `v` and `3 ∣ Nat.card (W.modPInertiaImage v p)` for a prime `p ≥ 3`, then
`¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ`. -/
theorem not_three_dvd_ord_of_three_dvd_inertia
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal))
    (hdvd : 3 ∣ Nat.card (W.modPInertiaImage v p)) :
    ¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ := by
  classical
  intro h3ord
  let Kv := v.adicCompletion K
  let M := divisionFieldAlg W v p
  let _ : DecidableEq ↥M := Classical.typeDecidableEq _
  have : FiniteDimensional Kv M := divisionFieldAlg_finiteDimensional W v hp
  have : IsGalois Kv M := divisionFieldAlg_isGalois W v p
  let _ := TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) M
  let _ := TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) M
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) M
  have := TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) M
  rw [natCard_modPInertiaImage_eq_ramificationIndex W v hp] at hdvd
  let I := TauCeti.LocalFieldsRamification.lowerRamificationGroup Kv ↥M 0
  have hI_card : Nat.card I = TauCeti.ramificationIndex Kv ↥M :=
    TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero Kv ↥M
  have : Finite Gal(↥M/Kv) := inferInstance
  let _ : Fintype I := Fintype.ofFinite I
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨τ₀, hτ₀_ord⟩ := exists_prime_orderOf_dvd_card (G := I) 3
    (by rw [← Nat.card_eq_fintype_card, hI_card]; exact hdvd)
  let τ : Gal(↥M/Kv) := τ₀.1
  have hτ_mem : τ ∈ I := τ₀.2
  have hτ_ord : orderOf τ = 3 := by rw [← hτ₀_ord]; exact Subgroup.orderOf_coe τ₀
  have hτ_pow3 : τ ^ 3 = 1 := by rw [← hτ_ord]; exact pow_orderOf_eq_one τ
  have hτ_ne1 : τ ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hτ_ord; omega
  let H : Subgroup Gal(↥M/Kv) := Subgroup.zpowers τ
  let F : IntermediateField Kv ↥M := IntermediateField.fixedField H
  have : FiniteDimensional Kv F := IntermediateField.finiteDimensional_left F
  let _ := TauCeti.finiteIntermediateFieldValuativeRel Kv ↥M F
  let _ := TauCeti.finiteIntermediateFieldTopology Kv ↥M F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv ↥M F
  have := TauCeti.finiteIntermediateField_valuativeExtension Kv ↥M F
  have := IntermediateField.valuativeExtension_of_isNonarchimedeanLocalField F
  have hfinFM : Module.finrank ↥F ↥M = 3 := by
    rw [IntermediateField.finrank_fixedField_eq_card H, Nat.card_zpowers, hτ_ord]
  have hI_FM : TauCeti.LocalFieldsRamification.lowerRamificationGroup (↥F) ↥M 0 = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff]
    let g' : Gal(↥M/Kv) := ((IntermediateField.fixingSubgroupEquiv F).symm g).1
    have hg'_mem : g' ∈ F.fixingSubgroup :=
      ((IntermediateField.fixingSubgroupEquiv F).symm g).2
    rw [IntermediateField.fixingSubgroup_fixedField H] at hg'_mem
    have hg'_I : g' ∈ I := (Subgroup.zpowers_le_of_mem hτ_mem) hg'_mem
    rw [TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff] at hg'_I
    intro x
    have hsmul : g • x = g' • x := by
      apply Subtype.ext
      change g (x : ↥M) = g' (x : ↥M)
      have := congrArg (fun f : Gal(↥M/↥F) ↦ f (x : ↥M))
        ((IntermediateField.fixingSubgroupEquiv F).apply_symm_apply g)
      exact this.symm
    rw [hsmul]; exact hg'_I x
  have htotFM : TauCeti.IsTotallyRamified ↥F ↥M :=
    TauCeti.LocalFieldsRamification.isTotallyRamified_of_lowerRamificationGroup_eq_top
      (le_refl 0) hI_FM
  have heFM : TauCeti.ramificationIndex ↥F ↥M = 3 := by
    rw [(TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank (↥F) ↥M).mp htotFM, hfinFM]
  have hram_tower : TauCeti.ramificationIndex Kv ↥M =
      TauCeti.ramificationIndex Kv ↥F * 3 := by
    rw [← heFM]
    exact TauCeti.ramificationIndex_tower (↥M) (K := Kv) (L := ↥F)
  let WM := (W.baseChange Kv).baseChange ↥M
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_minimal
    ↥(ValuativeRel.valuation ↥M).integer WM
  have : (WeierstrassCurve.minimal ↥(ValuativeRel.valuation ↥M).integer WM).IsElliptic :=
    WeierstrassCurve.isElliptic_minimal _ WM
  have : WeierstrassCurve.IsMinimal ↥(ValuativeRel.valuation ↥M).integer
      (WeierstrassCurve.minimal ↥(ValuativeRel.valuation ↥M).integer WM) := inferInstance
  have hgood := hasGoodReduction_minimal_divisionFieldAlg W v hv2 hpg hp hp3 hC
  have heq := twelve_mul_toAdd_normalizedValuation_u_eq W v hC hgood
  have h3dvd_Cu : (3 : ℤ) ∣ Multiplicative.toAdd (TauCeti.normalizedValuation ↥M C.u) := by
    obtain ⟨k, hk⟩ := h3ord
    have h12 : (3 : ℤ) * (4 * Multiplicative.toAdd (TauCeti.normalizedValuation ↥M C.u)) =
        (3 : ℤ) * (3 * ((TauCeti.ramificationIndex Kv ↥F : ℤ) * k)) := by
      have := heq
      rw [hram_tower, hk] at this
      push_cast at this
      linarith
    have h4 : 4 * Multiplicative.toAdd (TauCeti.normalizedValuation ↥M C.u) =
        3 * ((TauCeti.ramificationIndex Kv ↥F : ℤ) * k) :=
      mul_left_cancel₀ (by norm_num) h12
    have hcop : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left ⟨(TauCeti.ramificationIndex Kv ↥F : ℤ) * k, h4⟩
  obtain ⟨m, hm⟩ := h3dvd_Cu
  obtain ⟨πF, hπF⟩ := TauCeti.normalizedValuation_surjective (K := ↥F) (Multiplicative.ofAdd 1)
  let πM : (↥M)ˣ := Units.map (algebraMap ↥F ↥M : ↥F →* ↥M) πF
  have hπM_val : Multiplicative.toAdd (TauCeti.normalizedValuation ↥M πM) = 3 := by
    dsimp [πM]; rw [TauCeti.toAdd_normalizedValuation_algebraMap, hπF, heFM]; norm_num
  let u₀ : (↥M)ˣ := C.u * πM ^ (-m)
  have hu₀_val : TauCeti.normalizedValuation ↥M u₀ = 1 := by
    apply Multiplicative.toAdd.injective
    dsimp [u₀]
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hm, hπM_val, zsmul_eq_mul]
    push_cast; ring
  have hu₀_mem : (u₀ : ↥M) ∈ (ValuativeRel.valuation ↥M).integer := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hu₀_val, toAdd_one]
  have hu₀_inv_mem : ((u₀⁻¹ : (↥M)ˣ) : ↥M) ∈ (ValuativeRel.valuation ↥M).integer := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, hu₀_val, inv_one,
      toAdd_one]
  let u₀_int : (↥(ValuativeRel.valuation ↥M).integer)ˣ :=
    ⟨⟨u₀, hu₀_mem⟩, ⟨(u₀⁻¹ : (↥M)ˣ), hu₀_inv_mem⟩,
      Subtype.ext u₀.mul_inv, Subtype.ext u₀.inv_mul⟩
  have hτ_πM : τ (πM : ↥M) = (πM : ↥M) := by
    change τ (algebraMap ↥F ↥M (πF : ↥F)) = algebraMap ↥F ↥M (πF : ↥F)
    have hmemF : τ ∈ F.fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_fixedField H]
      exact Subgroup.mem_zpowers τ
    exact hmemF ⟨(πF : ↥F), (πF : ↥F).2⟩
  have hτ_Cu_ratio : τ (C.u : ↥M) * (C.u : ↥M)⁻¹ = τ (u₀ : ↥M) * (u₀⁻¹ : (↥M)ˣ) := by
    have hCu : C.u = u₀ * πM ^ m := by
      dsimp [u₀]; rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have hCu_inv : C.u⁻¹ = u₀⁻¹ * πM ^ (-m) := by
      apply inv_eq_of_mul_eq_one_right
      rw [hCu, mul_assoc, mul_left_comm (πM ^ m), ← mul_assoc u₀, mul_inv_cancel, one_mul,
        ← zpow_add, add_neg_cancel, zpow_zero]
    have hCu_val : (C.u : ↥M) = (u₀ : ↥M) * (πM : ↥M) ^ m := by
      have := congrArg (Units.val (α := ↥M)) hCu
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using this
    have hCu_inv_val : (C.u : ↥M)⁻¹ = (u₀⁻¹ : (↥M)ˣ) * (πM : ↥M) ^ (-m) := by
      have := congrArg (Units.val (α := ↥M)) hCu_inv
      simpa only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_zpow_eq_zpow_val] using this
    have hlhs : τ (C.u : ↥M) = τ (u₀ : ↥M) * (πM : ↥M) ^ m := by
      rw [hCu_val, map_mul, map_zpow₀, hτ_πM]
    rw [hlhs, hCu_inv_val]
    calc (τ (u₀ : ↥M) * (πM : ↥M) ^ m) * ((u₀⁻¹ : (↥M)ˣ) * (πM : ↥M) ^ (-m))
        = (τ (u₀ : ↥M) * (u₀⁻¹ : (↥M)ˣ)) * ((πM : ↥M) ^ m * (πM : ↥M) ^ (-m)) := by ring
      _ = τ (u₀ : ↥M) * (u₀⁻¹ : (↥M)ˣ) := by
          rw [← zpow_add₀ πM.ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have hτ_u₀_diff : τ • u₀_int.1 - u₀_int.1 ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation ↥M).integer := by
    have := (TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff).mp hτ_mem u₀_int.1
    simpa only [Int.reduceAdd, Int.toNat_one, pow_one] using this
  have hτ_ratio_mem : τ (C.u : ↥M) * (C.u : ↥M)⁻¹ - 1 ∈
      (ValuativeRel.valuation ↥M).integer := by
    rw [hτ_Cu_ratio]
    have hmul := ((τ • u₀_int.1 - u₀_int.1) * (u₀_int⁻¹ : _).1).2
    convert hmul using 1
    change τ (u₀ : ↥M) * (u₀⁻¹ : (↥M)ˣ) - 1 = (τ (u₀ : ↥M) - (u₀ : ↥M)) * (u₀⁻¹ : (↥M)ˣ)
    rw [sub_mul, Units.mul_inv]
  have hτ_ratio_sub : (⟨τ (C.u : ↥M) * (C.u : ↥M)⁻¹ - 1, hτ_ratio_mem⟩ :
      ↥(ValuativeRel.valuation ↥M).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation ↥M).integer := by
    have hmem : (τ • u₀_int.1 - u₀_int.1) * (u₀_int⁻¹ : _).1 ∈
        IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation ↥M).integer :=
      Ideal.mul_mem_right _ _ hτ_u₀_diff
    convert hmem using 1; apply Subtype.ext
    change τ (C.u : ↥M) * (C.u : ↥M)⁻¹ - 1 = (τ (u₀ : ↥M) - (u₀ : ↥M)) * (u₀⁻¹ : (↥M)ˣ)
    rw [hτ_Cu_ratio, sub_mul, Units.mul_inv]
  have hτ_res : ∀ a : ↥(ValuativeRel.valuation ↥M).integer,
      IsLocalRing.residue _ (AlgEquiv.integerRingEquiv τ a) = IsLocalRing.residue _ a := by
    intro a; rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    rw [AlgEquiv.integerRingEquiv_apply]
    have := (TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff).mp hτ_mem a
    simpa only [Int.reduceAdd, Int.toNat_one, pow_one] using this
  have h2_M := two_mem_maximalIdeal_of_dyadic v hv2 (M := ↥M)
  have hp_not_mem := prime_ge_three_notMem_maximalIdeal v hv2 hp hp3 (M := ↥M)
  have hτ_fix_WM := point_fix_of_order_three_inertia_residue_one h2_M hp_not_mem τ hτ_pow3
    hτ_res hC hgood hτ_ratio_sub
  exact hτ_ne1 (divisionFieldAlg_eq_one_of_forall_point_fix W v p τ hτ_fix_WM)

/-- **Freitas–Siksek Lemma 3.6**: at a dyadic prime `v ∈ NumberField.dyadicPrimes K` where `W` has
potential good reduction and for any prime `p ≥ 3`, `3 ∤ (v.valuation K).ord W.Δ` if and only if
`3 ∣ Nat.card (W.modPInertiaImage v p)`. -/
theorem three_dvd_inertia_iff_of_dyadic
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv2 : v ∈ NumberField.dyadicPrimes K)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal)) :
    ¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ ↔
      3 ∣ Nat.card (W.modPInertiaImage v p) :=
  ⟨three_dvd_inertia_of_not_three_dvd_ord W v hv2 hp hp3 hpg,
    not_three_dvd_ord_of_three_dvd_inertia W v hv2 hp hp3 hpg⟩

end MainCriterion

end PaperLib.NumberTheory
