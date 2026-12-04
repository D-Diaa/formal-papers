module

public import PaperLib.NumberTheory.GaloisDeformation.PotentialGoodInertia

import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Unramified

/-!
# Tate Uniformization and Mod-`p` Inertia Criterion

This module proves the mod-`p` inertia divisibility criterion at tame primes `v ∤ p` (`p ≥ 5`):
`p ∣ Nat.card (W.modPInertiaImage v p)` holds if and only if `W` has potential multiplicative
reduction at `v` (i.e., fails to have potential good reduction) and
`p ∤ (v.valuation K).ord W.j`.

## Main results

- `PaperLib.NumberTheory.inertia_dvd_iff_potentialMultiplicative`: Freitas–Siksek Lemma 3.4,
  characterizing when `p ∣ Nat.card (W.modPInertiaImage v p)` for `p ≥ 5` and `v ∤ p`.

## References

- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), no. 8, 1395–1415, Lemma 3.4.
  DOI: `10.1112/s0010437x14007957`.
- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) 88 (1968),
  no. 3, 492–517. DOI: `10.2307/1970722`.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### Section 1: Index-two subgroup and curve-cast helpers -/

private lemma normal_of_index_eq_two {G : Type*} [Group G] (H : Subgroup G) (h2 : H.index = 2) :
    H.Normal := by
  have _ : Finite (G ⧸ H) := by
    rw [Subgroup.index_eq_card] at h2
    exact Nat.finite_of_card_ne_zero (by omega)
  classical
  constructor
  intro h hh g
  by_cases hg : g ∈ H
  · exact H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)
  · by_contra hnot
    have hcard : Nat.card (G ⧸ H) = 2 := by rwa [← Subgroup.index_eq_card]
    let q : G → G ⧸ H := QuotientGroup.mk
    have hne1 : q g ≠ q 1 := by
      intro he
      have : (1⁻¹ * g : G) ∈ H := QuotientGroup.eq.mp he.symm
      exact hg (by simpa using this)
    have hne2 : q (g * h * g⁻¹) ≠ q 1 := by
      intro he
      have : (1⁻¹ * (g * h * g⁻¹) : G) ∈ H := QuotientGroup.eq.mp he.symm
      exact hnot (by simpa using this)
    have heq : q (g * h * g⁻¹) = q g := by
      have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      have hc : Fintype.card (G ⧸ H) = 2 := by rwa [← Nat.card_eq_fintype_card]
      have hsub : ({q 1, q g} : Finset (G ⧸ H)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne1.symm, hc]
      have hmem : q (g * h * g⁻¹) ∈ ({q 1, q g} : Finset (G ⧸ H)) := by
        rw [hsub]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h1 | h2'
      · exact absurd h1 hne2
      · exact Finset.mem_singleton.mp h2'
    have hmem' : g⁻¹ * (g * h * g⁻¹) ∈ H := QuotientGroup.eq.mp heq.symm
    have hg_inv : g⁻¹ ∈ H := by
      have h' : g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ := by group
      rw [h'] at hmem'
      have := H.mul_mem (H.inv_mem hh) hmem'
      simpa [mul_assoc] using this
    exact hg (by simpa using H.inv_mem hg_inv)

private lemma dvd_natCard_range_iff_of_index_dvd_two {G A : Type*} [Group G] [Group A]
    (H : Subgroup G) (hidx : H.index ∣ 2) (φ : G →* A)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ Nat.card φ.range ↔ p ∣ Nat.card (φ.comp H.subtype).range := by
  have hle : (φ.comp H.subtype).range ≤ φ.range := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h.1, rfl⟩
  have hnormH : H.Normal := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hidx with h1 | h2
    · rw [Subgroup.index_eq_one.mp h1]
      infer_instance
    · exact normal_of_index_eq_two H h2
  let K' : Subgroup φ.range := (φ.comp H.subtype).range.subgroupOf φ.range
  have hcardK' : Nat.card K' = Nat.card (φ.comp H.subtype).range :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have _ : K'.Normal := by
    constructor
    rintro ⟨a, ha⟩ ⟨⟨h, hh⟩, hEq⟩ ⟨b, ⟨g₂, rfl⟩⟩
    have hEq' : φ h = a := hEq
    refine ⟨⟨g₂ * h * g₂⁻¹, hnormH.conj_mem h hh g₂⟩, ?_⟩
    change φ (g₂ * h * g₂⁻¹) = φ g₂ * a * (φ g₂)⁻¹
    rw [map_mul, map_mul, map_inv, hEq']
  have hmul : Nat.card K' * K'.index = Nat.card φ.range := Subgroup.card_mul_index K'
  have hidxK'_dvd : K'.index ∣ H.index := by
    let ψ : G →* φ.range ⧸ K' := (QuotientGroup.mk' K').comp φ.rangeRestrict
    have hker : H ≤ ψ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (φ.rangeRestrict g) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨⟨g, hg⟩, rfl⟩
    have hsurj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective K').comp φ.rangeRestrict_surjective
    let q : G ⧸ H →* φ.range ⧸ K' := QuotientGroup.lift H ψ hker
    have hq_surj : Function.Surjective q := fun y ↦ by
      obtain ⟨g, rfl⟩ := hsurj y
      exact ⟨QuotientGroup.mk g, rfl⟩
    have _ : Finite (G ⧸ H) := by
      have hpos : H.index ≠ 0 := fun h0 ↦ by
        rw [h0] at hidx
        exact absurd (Nat.eq_zero_of_zero_dvd hidx) (by norm_num)
      rw [Subgroup.index_eq_card] at hpos
      exact Nat.finite_of_card_ne_zero hpos
    have hcard_q : Nat.card (φ.range ⧸ K') = Nat.card q.range := by
      rw [MonoidHom.range_eq_top.mpr hq_surj]
      exact (Nat.card_congr (Equiv.Set.univ _)).symm
    have hdvd : Nat.card q.range ∣ Nat.card (G ⧸ H) := by
      have hm := Subgroup.card_mul_index q.ker
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange q).toEquiv] at hm
      exact ⟨Nat.card q.ker, by rw [mul_comm, hm]⟩
    rwa [Subgroup.index_eq_card, Subgroup.index_eq_card, hcard_q]
  have hp_not_dvd : ¬ p ∣ K'.index := fun hd ↦
    absurd (Nat.le_of_dvd (by norm_num) (dvd_trans hd (dvd_trans hidxK'_dvd hidx))) (by omega)
  rw [← hmul, hcardK']
  exact ⟨fun h ↦ (hp.dvd_mul.mp h).resolve_right hp_not_dvd, fun h ↦ dvd_mul_of_dvd_left h _⟩

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private lemma normal_of_finrank_dvd_two {F L : Type u} [Field F] [CharZero F]
    [Field L] [Algebra F L] [FiniteDimensional F L] (hdeg : Module.finrank F L ∣ 2) :
    Normal F L := by
  rcases (Nat.dvd_prime Nat.prime_two).mp hdeg with h1 | h2
  · have hsurj : Function.Surjective (Algebra.linearMap F L) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self, h1])).mp (algebraMap F L).injective
    let e : F ≃ₐ[F] L :=
      AlgEquiv.ofBijective (Algebra.ofId F L) ⟨(algebraMap F L).injective, hsurj⟩
    exact Normal.of_algEquiv e
  · have _ : Algebra.IsQuadraticExtension F L := ⟨h2⟩
    have _ : IsGalois F L := Algebra.IsQuadraticExtension.isGalois F L
    exact inferInstance

private lemma tateCurveAt_algebraicExtension_eq_normalized
    {F L : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (q : Lˣ)
    (hq_ext : @Norm.norm L (TauCeti.algebraicExtensionNormedField F L).toNorm (q : L) < 1)
    (hq_norm : let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel F L
      let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology F L
      have _ : IsNonarchimedeanLocalField L :=
        TauCeti.finiteExtension_isNonarchimedeanLocalField F L
      @Norm.norm L (TauCeti.normalizedNormedField L).toNorm (q : L) < 1) :
    let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel F L
    let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology F L
    have _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField F L
    @TauCeti.tateCurveAt L (TauCeti.algebraicExtensionNormedField F L).toNormedCommRing
      (TauCeti.algebraicExtensionNormedField_completeSpace F L)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F L) q hq_ext =
    @TauCeti.tateCurveAt L (TauCeti.normalizedNormedField L).toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace L)
      (TauCeti.normalizedNormedField_isUltrametricDist L) q hq_norm := by
  dsimp only
  let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel F L
  let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology F L
  have _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField F L
  let N₁ : NormedField L := TauCeti.algebraicExtensionNormedField F L
  let N₂ : NormedField L := TauCeti.normalizedNormedField L
  rw [@TauCeti.tateCurveAt_def L N₁.toNormedCommRing
      (TauCeti.algebraicExtensionNormedField_completeSpace F L)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F L) q hq_ext,
    @TauCeti.tateCurveAt_def L N₂.toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace L)
      (TauCeti.normalizedNormedField_isUltrametricDist L) q hq_norm]
  congr 1
  ext f
  rw [@TauCeti.evalIntSeries_apply L N₁.toNormedCommRing
      (TauCeti.algebraicExtensionNormedField_completeSpace F L)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist F L) (q : L) hq_ext f,
    @TauCeti.evalIntSeries_apply L N₂.toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace L)
      (TauCeti.normalizedNormedField_isUltrametricDist L) (q : L) hq_norm f]
  have htop : N₁.toUniformSpace.toTopologicalSpace = N₂.toUniformSpace.toTopologicalSpace :=
    (TauCeti.normalizedNormedField_topology_eq L).symm
  have htsum : ∀ (T₁ T₂ : TopologicalSpace L) (g : ℕ → L), T₁ = T₂ →
      @tsum L ℕ _ T₁ g (SummationFilter.unconditional ℕ) =
        @tsum L ℕ _ T₂ g (SummationFilter.unconditional ℕ) := by
    rintro T₁ _ g rfl
    rfl
  exact htsum _ _ _ htop

private lemma natCard_torsionBy_of_divisionField_map_le
    {L : Type u} [Field L] [CharZero L]
    (W : WeierstrassCurve L) [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (M : IntermediateField L (AlgebraicClosure L)) [DecidableEq M]
    (hdiv_le : IntermediateField.map (separableClosure L (AlgebraicClosure L)).val
      (W.divisionField p) ≤ M) :
    Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) = p ^ 2 := by
  let Ω := AlgebraicClosure L
  let _ : DecidableEq Ω := Classical.decEq _
  let f_M : (W.baseChange M).toAffine.Point →+ (W.baseChange Ω).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) M.val
  have hf_inj : Function.Injective f_M :=
    WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) M.val
  let hmap : AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ) →+
      W.torsionPoints L p :=
    { toFun := fun P ↦ ⟨f_M P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_M)
      map_add' := fun P Q ↦ Subtype.ext (map_add f_M P.1 Q.1) }
  have hmap_inj : Function.Injective hmap := fun P Q h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hcard_Ω : Nat.card (W.torsionPoints L p) = p ^ 2 := natCard_torsionPoints_eq W hp.ne_zero
  have _ : Finite (W.torsionPoints L p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) :=
    Finite.of_injective hmap hmap_inj
  have hle1 : p ^ 2 ≤
      Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) := by
    let j_div : W.divisionField p →ₐ[L] M :=
      (IntermediateField.inclusion hdiv_le).comp
        (IntermediateField.equivMap (W.divisionField p) (separableClosure L Ω).val).toAlgHom
    have hcard_div : @Nat.card
        (AddSubgroup.torsionBy (@WeierstrassCurve.Affine.Point (W.divisionField p) _
          (W.baseChange (W.divisionField p)).toAffine)
          (p : ℤ)) = p ^ 2 := by
      classical
      exact WeierstrassCurve.natCard_torsionBy_of_divisionField_le
        (by exact_mod_cast hp.ne_zero) (le_refl _)
    rw [← hcard_div]
    classical
    let f_div : (W.baseChange (W.divisionField p)).toAffine.Point →+
        (W.baseChange M).toAffine.Point :=
      WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j_div
    let hdiv_map : AddSubgroup.torsionBy
        (W.baseChange (W.divisionField p)).toAffine.Point (p : ℤ) →+
        AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ) :=
      { toFun := fun P ↦ ⟨f_div P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
        map_zero' := Subtype.ext (map_zero f_div)
        map_add' := fun P Q ↦ Subtype.ext (map_add f_div P.1 Q.1) }
    have hdiv_inj : Function.Injective hdiv_map := fun P Q h ↦
      Subtype.ext (WeierstrassCurve.Affine.Point.map_injective j_div (congrArg Subtype.val h))
    exact Nat.card_le_card_of_injective hdiv_map hdiv_inj
  have hle2 : Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) ≤
      Nat.card (W.torsionPoints L p) :=
    Nat.card_le_card_of_injective hmap hmap_inj
  omega

/-! ### Section 2: Tate curve inertia criterion -/

private lemma exists_inertia_ne_of_not_dvd_normalizedValuation
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {p : ℕ} (hp : p.Prime)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ≠ 0)
    (q : Lˣ)
    (hndvd : ¬ (p : ℤ) ∣ Multiplicative.toAdd (TauCeti.normalizedValuation L q))
    {u : (AlgebraicClosure L)ˣ}
    (hu : u ^ p = Units.map (algebraMap L (AlgebraicClosure L) : L →* AlgebraicClosure L) q) :
    ∃ σ ∈ TauCeti.inertiaSubgroup L,
      σ.toAlgHom (u : AlgebraicClosure L) ≠ (u : AlgebraicClosure L) := by
  classical
  let Ω := AlgebraicClosure L
  let K_ur := TauCeti.maximalUnramifiedExtension L Ω
  have hchar_ndvd :
      ¬ ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ∣ p := by
    intro hd
    apply hp_res
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul, ringChar.Nat.cast_ringChar, zero_mul]
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer L
  have hπ_val : TauCeti.normalizedValuation L π = Multiplicative.ofAdd 1 :=
    (TauCeti.isUniformizer_def π).mp hπ
  set n : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation L q)
  let q_unit : Lˣ := q * π ^ (-n)
  have hqu_mem : q_unit ∈ TauCeti.unitFiltration L 0 :=
    TauCeti.mul_zpow_neg_mem_unitFiltration_zero hπ_val q
  have hq_eq : q = q_unit * π ^ n := by
    dsimp [q_unit]; group
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * n + b * (p : ℤ) = 1 := by
    have hcop : IsCoprime n (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hndvd |>.symm
    obtain ⟨a, b, h⟩ := hcop
    exact ⟨a, b, h⟩
  obtain ⟨w_val, hw_val⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (q_unit : L)) hp.pos
  have hw_mem : w_val ∈ K_ur :=
    TauCeti.mem_maximalUnramifiedExtension_of_pow_eq hchar_ndvd hqu_mem hw_val
  have hw_ne : w_val ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hw_val
    exact ((map_ne_zero_iff _ (algebraMap L Ω).injective).mpr q_unit.ne_zero) hw_val.symm
  let w : Ωˣ := Units.mk0 w_val hw_ne
  have hw_pow : w ^ p = Units.map (algebraMap L Ω : L →* Ω) q_unit :=
    Units.ext (by simpa [w] using hw_val)
  let π_Ω : Ωˣ := Units.map (algebraMap L Ω : L →* Ω) π
  let y : Ωˣ := (u * w⁻¹) ^ a * π_Ω ^ b
  have hy_pow : (y : Ω) ^ p = algebraMap L Ω (π : L) := by
    have hyu : y ^ p = π_Ω := by
      calc y ^ p
          = ((u * w⁻¹) ^ a) ^ p * (π_Ω ^ b) ^ p := by rw [mul_pow]
        _ = ((u * w⁻¹) ^ p) ^ a * π_Ω ^ (b * (p : ℤ)) := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm a (p : ℤ), zpow_mul, zpow_natCast,
                ← zpow_natCast (π_Ω ^ b), ← zpow_mul]
        _ = (π_Ω ^ n) ^ a * π_Ω ^ (b * (p : ℤ)) := by
              congr 2
              rw [mul_pow, inv_pow, hu, hw_pow, hq_eq, map_mul, map_zpow]
              change Units.map (algebraMap L Ω : L →* Ω) q_unit * π_Ω ^ n *
                (Units.map (algebraMap L Ω : L →* Ω) q_unit)⁻¹ = π_Ω ^ n
              rw [mul_comm (Units.map (algebraMap L Ω : L →* Ω) q_unit) (π_Ω ^ n),
                mul_assoc, mul_inv_cancel, mul_one]
        _ = π_Ω ^ (a * n + b * (p : ℤ)) := by
              rw [← zpow_mul, mul_comm n a, zpow_add]
        _ = π_Ω := by rw [hab, zpow_one]
    exact congrArg Units.val hyu
  have hirr : Irreducible (Polynomial.X ^ p -
      Polynomial.C ((algebraMap L K_ur) (π : L))) :=
    TauCeti.X_pow_sub_C_irreducible_maximalUnramifiedExtension hπ hp.ne_zero
  have hy_root : Polynomial.aeval (y : Ω)
      (Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L))) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IsScalarTower.algebraMap_apply L K_ur Ω, hy_pow, sub_self]
  have hy_int : IsIntegral K_ur (y : Ω) :=
    ⟨Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L)),
      Polynomial.monic_X_pow_sub_C _ hp.ne_zero, hy_root⟩
  have hmin_y : minpoly K_ur (y : Ω) =
      Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L)) :=
    (minpoly.eq_of_irreducible_of_monic hirr hy_root
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
  have hsep : (Polynomial.X ^ p - (1 : Polynomial Ω)).Separable := by
    have h1 : (Polynomial.X ^ p - Polynomial.C (1 : Ω)).Separable :=
      Polynomial.separable_X_pow_sub_C (1 : Ω) (by exact_mod_cast hp.ne_zero) one_ne_zero
    simpa using h1
  have hcard_roots : (Polynomial.X ^ p - (1 : Polynomial Ω)).roots.card = p := by
    have hsp := IsAlgClosed.splits (Polynomial.X ^ p - (1 : Polynomial Ω))
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsp]
    have h1 : (Polynomial.X ^ p - Polynomial.C (1 : Ω)).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C (1 : Ω)
    simpa using h1
  have hex_ζ : ∃ ζ : Ω, ζ ^ p = 1 ∧ ζ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Polynomial.X ^ p - (1 : Polynomial Ω)).roots.toFinset ⊆ {1} := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (by
          have hdeg : (Polynomial.X ^ p - Polynomial.C (1 : Ω)).natDegree = p :=
            Polynomial.natDegree_X_pow_sub_C (1 : Ω)
          intro h0; simp [h0] at hdeg; exact hp.ne_zero hdeg.symm)] at hz
      have hzpow : z ^ p = 1 := by
        simpa [Polynomial.IsRoot, sub_eq_zero] using hz
      exact Finset.mem_singleton.mpr (hall z hzpow)
    have hle : (Polynomial.X ^ p - (1 : Polynomial Ω)).roots.card ≤ 1 := by
      rw [← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [hcard_roots] at hle
    exact absurd hle (not_le_of_gt hp.one_lt)
  obtain ⟨ζ, hζ_pow, hζ_ne⟩ := hex_ζ
  have hyζ_root : Polynomial.aeval (ζ * (y : Ω))
      (Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L))) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IsScalarTower.algebraMap_apply L K_ur Ω, mul_pow, hζ_pow, one_mul, hy_pow, sub_self]
  have hyζ_int : IsIntegral K_ur (ζ * (y : Ω)) :=
    ⟨Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L)),
      Polynomial.monic_X_pow_sub_C _ hp.ne_zero, hyζ_root⟩
  have hmin_yζ : minpoly K_ur (ζ * (y : Ω)) =
      Polynomial.X ^ p - Polynomial.C ((algebraMap L K_ur) (π : L)) :=
    (minpoly.eq_of_irreducible_of_monic hirr hyζ_root
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
  let pb₁ := IntermediateField.adjoin.powerBasis hy_int
  let pb₂ := IntermediateField.adjoin.powerBasis hyζ_int
  have hmin_pb : minpoly K_ur pb₁.gen = minpoly K_ur pb₂.gen := by
    have h1 : minpoly K_ur pb₁.gen = minpoly K_ur (y : Ω) := by
      have hinj := (IntermediateField.val (IntermediateField.adjoin (↥K_ur) {(y : Ω)})).injective
      have h := minpoly.algHom_eq
        (IntermediateField.val (IntermediateField.adjoin (↥K_ur) {(y : Ω)})) hinj pb₁.gen
      simpa [pb₁, IntermediateField.adjoin.powerBasis_gen] using h.symm
    have h2 : minpoly K_ur pb₂.gen = minpoly K_ur (ζ * (y : Ω)) := by
      have hinj :=
        (IntermediateField.val (IntermediateField.adjoin (↥K_ur) {ζ * (y : Ω)})).injective
      have h := minpoly.algHom_eq
        (IntermediateField.val (IntermediateField.adjoin (↥K_ur) {ζ * (y : Ω)})) hinj pb₂.gen
      simpa [pb₂, IntermediateField.adjoin.powerBasis_gen] using h.symm
    rw [h1, h2, hmin_y, hmin_yζ]
  let χ : IntermediateField.adjoin (↥K_ur) {(y : Ω)} ≃ₐ[↥K_ur]
      IntermediateField.adjoin (↥K_ur) {ζ * (y : Ω)} := pb₁.equivOfMinpoly pb₂ hmin_pb
  have _ : Normal K_ur Ω := Normal.tower_top_of_normal L K_ur Ω
  let σ_ur : Gal(Ω/K_ur) := χ.liftNormal Ω
  let σ : Field.absoluteGaloisGroup L := σ_ur.restrictScalars L
  have hσ_mem : σ ∈ TauCeti.inertiaSubgroup L := by
    rw [TauCeti.mem_inertiaSubgroup_iff]
    intro x hx
    exact σ_ur.commutes ⟨x, hx⟩
  have hσ_y : σ.toAlgHom (y : Ω) = ζ * (y : Ω) := by
    have hlift := χ.liftNormal_commutes Ω pb₁.gen
    have hgen := pb₁.equivOfMinpoly_gen pb₂ hmin_pb
    rw [hgen] at hlift
    simpa [σ, σ_ur, pb₁, pb₂, IntermediateField.adjoin.powerBasis_gen] using hlift
  refine ⟨σ, hσ_mem, fun hfix_u ↦ ?_⟩
  have hfix_w : σ.toAlgHom (w : Ω) = (w : Ω) :=
    (TauCeti.mem_inertiaSubgroup_iff.mp hσ_mem) w_val hw_mem
  have hfix_π : σ.toAlgHom (π_Ω : Ω) = (π_Ω : Ω) := σ.commutes (π : L)
  have hfix_y : σ.toAlgHom (y : Ω) = (y : Ω) := by
    have hval : (y : Ω) = ((u : Ω) * (w : Ω)⁻¹) ^ a * (π_Ω : Ω) ^ b := by
      simp [y]
    rw [hval, map_mul, map_zpow₀, map_zpow₀, map_mul, map_inv₀, hfix_u, hfix_w, hfix_π]
  rw [hfix_y] at hσ_y
  have hζ1 : ζ = 1 :=
    (mul_right_cancel₀ y.ne_zero (by rw [one_mul]; exact hσ_y)).symm
  exact hζ_ne hζ1

private lemma tate_torsionByMap_pow_eq_self
    {L : Type u} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {M : Type u} [NormedField M] [NormedAlgebra L M] [CompleteSpace M] [IsUltrametricDist M]
    [DecidableEq M]
    (q : Lˣ) (hq : ‖(q : L)‖ < 1) (p : ℕ)
    (σM : M ≃ₐ[L] M) (hcont : Continuous (σM : M → M))
    (hfix_μ : ∀ ζ : rootsOfUnity p M, restrictRootsOfUnity σM.toAlgHom p ζ = ζ)
    (P : Submodule.torsionBy ℤ
      ((TauCeti.tateCurveAt q hq).baseChange M).toAffine.Point (p : ℤ)) :
    ((TauCeti.torsionByMap (p : ℤ)
      (WeierstrassCurve.Affine.Point.map
        (W' := (TauCeti.tateCurveAt q hq).toAffine) σM.toAlgHom).toIntLinearMap) ^ p) P = P := by
  let T := Submodule.torsionBy ℤ
    ((TauCeti.tateCurveAt q hq).baseChange M).toAffine.Point (p : ℤ)
  let fσ : T →ₗ[ℤ] T :=
    TauCeti.torsionByMap (p : ℤ)
      (WeierstrassCurve.Affine.Point.map
        (W' := (TauCeti.tateCurveAt q hq).toAffine) σM.toAlgHom).toIntLinearMap
  let g : T →ₗ[ℤ] T := fσ - LinearMap.id
  have hsq : g ^ 2 = 0 :=
    TauCeti.torsionByMap_tateCurveAt_sub_id_sq_eq_zero q hq p σM.toAlgHom hcont hfix_μ
  have hiter : ∀ k : ℕ, (fσ ^ k) P = P + (k : ℤ) • g P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : fσ (g P) = g P := by
        have h0 := LinearMap.congr_fun hsq P
        rw [sq, mul_apply_eq_comp, LinearMap.zero_apply] at h0
        have h1 : fσ (g P) - g P = 0 := by
          simpa [g, LinearMap.sub_apply, LinearMap.id_apply] using h0
        exact sub_eq_zero.mp h1
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_zsmul, hstep]
      have hfP : fσ P = P + g P := by
        simp [g, LinearMap.sub_apply, LinearMap.id_apply]
      rw [hfP, Nat.cast_succ, add_zsmul, one_zsmul]
      abel
  rw [hiter p]
  have htor : (p : ℤ) • g P = 0 := Subtype.ext (by
    rw [Submodule.coe_smul, ZeroMemClass.coe_zero]
    exact (g P).2)
  rw [htor, add_zero]

private lemma tate_torsionByMap_eq_self_of_fix_u_and_μ
    {L : Type u} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {M : Type u} [NormedField M] [NormedAlgebra L M] [CompleteSpace M] [IsUltrametricDist M]
    [DecidableEq M]
    (q : Lˣ) (hq : ‖(q : L)‖ < 1) (p : ℕ)
    (u_M : Mˣ) (hu_M : u_M ^ p = Units.map (algebraMap L M : L →* M) q)
    (σM : M ≃ₐ[L] M) (hcont : Continuous (σM : M → M))
    (hfix_μ : ∀ ζ : rootsOfUnity p M, restrictRootsOfUnity σM.toAlgHom p ζ = ζ)
    (hσM_u : Units.map (σM.toAlgHom : M →* M) u_M = u_M)
    (P : Submodule.torsionBy ℤ
      ((TauCeti.tateCurveAt q hq).baseChange M).toAffine.Point (p : ℤ)) :
    TauCeti.torsionByMap (p : ℤ)
      (WeierstrassCurve.Affine.Point.map
        (W' := (TauCeti.tateCurveAt q hq).toAffine) σM.toAlgHom).toIntLinearMap P = P := by
  let fσ := TauCeti.torsionByMap (p : ℤ)
    (WeierstrassCurve.Affine.Point.map
      (W' := (TauCeti.tateCurveAt q hq).toAffine) σM.toAlgHom).toIntLinearMap
  let P₀ := TauCeti.tateDivisionPoint q hq p u_M hu_M
  have hfix_div : fσ P₀ = P₀ :=
    (TauCeti.torsionByMap_tateDivisionPoint_eq_self_iff q hq p σM.toAlgHom hcont u_M hu_M).mpr
      hσM_u
  let expP := TauCeti.tateTorsionExponent M q hq p P
  obtain ⟨k, hk⟩ := Quotient.exists_rep expP
  have hsub_ker : TauCeti.tateTorsionExponent M q hq p (P - k • P₀) = 0 := by
    rw [map_sub, map_zsmul, TauCeti.tateTorsionExponent_tateDivisionPoint]
    have : expP = k • (1 : QuotSMulTop (p : ℤ) ℤ) := by
      rw [← hk]
      change (Submodule.Quotient.mk k : QuotSMulTop (p : ℤ) ℤ) =
        k • (Submodule.Quotient.mk (1 : ℤ) : QuotSMulTop (p : ℤ) ℤ)
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [← this, sub_self]
  obtain ⟨ζ, hζ⟩ :=
    (TauCeti.exact_tateRootsOfUnityHom_tateTorsionExponent M q hq p _).mp hsub_ker
  have hP_eq : P = TauCeti.tateRootsOfUnityHom M q hq p ζ + k • P₀ := by
    rw [hζ]; abel
  have hfix_ζ : fσ (TauCeti.tateRootsOfUnityHom M q hq p ζ) =
      TauCeti.tateRootsOfUnityHom M q hq p ζ := by
    have := TauCeti.torsionByMap_tateRootsOfUnityHom q hq p σM.toAlgHom hcont (Additive.toMul ζ)
    rw [hfix_μ (Additive.toMul ζ)] at this
    simpa using this
  rw [hP_eq, map_add, map_zsmul, hfix_ζ, hfix_div]

private lemma dvd_natCard_localInertiaImage_tateCurveAt_iff
    {L : Type u} [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [DecidableEq (AlgebraicClosure L)]
    {p : ℕ} (hp : p.Prime)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ≠ 0)
    (q : Lˣ)
    (hq : @Norm.norm L (TauCeti.normalizedNormedField L).toNorm (q : L) < 1) :
    p ∣ Nat.card (localInertiaImage L
      (@TauCeti.tateCurveAt L (TauCeti.normalizedNormedField L).toNormedCommRing
        (TauCeti.normalizedNormedField_completeSpace L)
        (TauCeti.normalizedNormedField_isUltrametricDist L) q hq) p) ↔
      ¬ (p : ℤ) ∣ Multiplicative.toAdd (TauCeti.normalizedValuation L q) := by
  let _ : NormedField L := TauCeti.normalizedNormedField L
  have _ : CompleteSpace L := TauCeti.normalizedNormedField_completeSpace L
  have _ : IsUltrametricDist L := TauCeti.normalizedNormedField_isUltrametricDist L
  let E := TauCeti.tateCurveAt q hq
  let Ω := AlgebraicClosure L
  have hcop_char : p.Coprime
      (ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer)) := by
    let k_L := IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer
    have _ : CharP k_L (ringChar k_L) := ringChar.charP k_L
    have hrc_prime : (ringChar k_L).Prime := by
      rcases CharP.char_is_prime_or_zero k_L (ringChar k_L) with hpr | h0
      · exact hpr
      · exfalso
        have _ : CharP k_L 0 := h0 ▸ ringChar.charP k_L
        have _ : CharZero k_L := CharP.charP_to_charZero k_L
        have _ : Infinite k_L := CharZero.infinite k_L
        exact not_finite k_L
    refine hp.coprime_iff_not_dvd.mpr fun hd ↦ hp_res ?_
    have hpeq : p = ringChar k_L := (Nat.prime_dvd_prime_iff_eq hp hrc_prime).mp hd
    rw [hpeq]
    exact ringChar.Nat.cast_ringChar
  obtain ⟨u_val, hu_val⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (q : L)) hp.pos
  have hu_ne : u_val ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at hu_val
    exact ((map_ne_zero_iff _ (algebraMap L Ω).injective).mpr q.ne_zero) hu_val.symm
  let u_Ω : Ωˣ := Units.mk0 u_val hu_ne
  have hu_Ω : u_Ω ^ p = Units.map (algebraMap L Ω : L →* Ω) q :=
    Units.ext (by simpa [u_Ω] using hu_val)
  have _ : E.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  let M_div : IntermediateField L Ω :=
    IntermediateField.map (separableClosure L Ω).val (E.divisionField p)
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : FiniteDimensional L (E.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField E p
  have _ : FiniteDimensional L M_div := by
    let e := IntermediateField.equivMap (E.divisionField p) (separableClosure L Ω).val
    exact Module.Finite.equiv e.toLinearEquiv
  have hu_int : IsIntegral L u_val :=
    ⟨Polynomial.X ^ p - Polynomial.C (q : L), Polynomial.monic_X_pow_sub_C _ hp.ne_zero, by
      simp [hu_val]⟩
  have _ : FiniteDimensional L (IntermediateField.adjoin L {u_val}) :=
    IntermediateField.adjoin.finiteDimensional hu_int
  let M₀ : IntermediateField L Ω := M_div ⊔ IntermediateField.adjoin L {u_val}
  have _ : FiniteDimensional L M₀ :=
    IntermediateField.finiteDimensional_sup M_div (IntermediateField.adjoin L {u_val})
  let M : IntermediateField L Ω := IntermediateField.normalClosure L M₀ Ω
  have _ : FiniteDimensional L M := normalClosure.is_finiteDimensional L M₀ Ω
  have _ : Normal L M := normalClosure.normal L M₀ Ω
  let _ : DecidableEq M := Classical.decEq _
  let _ : ValuativeRel M := TauCeti.algebraicExtensionValuativeRel L M
  have _ : ValuativeExtension L M := TauCeti.algebraicExtension_valuativeExtension L M
  let N_L : NormedField L := TauCeti.normalizedNormedField L
  let N_M : NormedField M := TauCeti.algebraicExtensionNormedField L M
  let hNA_LM : @NormedAlgebra L M N_L N_M.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun r x ↦ by
        let _ : NormedField M := N_M
        rw [Algebra.smul_def, norm_mul,
          TauCeti.algebraicExtensionNormedField_norm_algebraMap,
          TauCeti.normalizedNormedField_norm_def] }
  have hu_mem : u_val ∈ M :=
    (le_sup_right.trans (IntermediateField.le_normalClosure M₀))
      (IntermediateField.mem_adjoin_simple_self L u_val)
  let u_M : Mˣ := Units.mk0 ⟨u_val, hu_mem⟩ (fun h0 ↦ hu_ne (congrArg Subtype.val h0))
  have hu_M : u_M ^ p = Units.map (algebraMap L M : L →* M) q := by
    apply Units.ext
    apply Subtype.ext
    simpa [u_M] using hu_val
  let f_M : (E.baseChange M).toAffine.Point →+ (E.baseChange Ω).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val
  have hf_inj : Function.Injective f_M :=
    WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) M.val
  let hmap : AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ) →+
      E.torsionPoints L p :=
    { toFun := fun P ↦ ⟨f_M P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_M)
      map_add' := fun P Q ↦ Subtype.ext (map_add f_M P.1 Q.1) }
  have hmap_inj : Function.Injective hmap := fun P Q h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hcard_Ω : Nat.card (E.torsionPoints L p) = p ^ 2 :=
    natCard_torsionPoints_eq E hp.ne_zero
  have hcard_M : Nat.card (AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ)) =
      p ^ 2 :=
    natCard_torsionBy_of_divisionField_map_le E hp M
      (le_sup_left.trans (IntermediateField.le_normalClosure M₀))
  have _ : Finite (E.torsionPoints L p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite (AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_M]; exact pow_ne_zero 2 hp.ne_zero)
  let e_tor : AddSubgroup.torsionBy (E.baseChange M).toAffine.Point (p : ℤ) ≃+
      E.torsionPoints L p :=
    AddEquiv.ofBijective hmap (hmap_inj.bijective_of_nat_card_le (by rw [hcard_M, hcard_Ω]))
  have hcont_of_gal : ∀ σM : Gal(M/L),
      @Continuous M M N_M.toUniformSpace.toTopologicalSpace N_M.toUniformSpace.toTopologicalSpace
        σM := fun σM ↦
    @AlgEquiv.continuous_of_valuativeExtension L _ _ _ _ M _ _ _ _ _
      (TauCeti.algebraicExtensionNormedFieldTopology L M)
      (TauCeti.algebraicExtension_isValuativeTopology L M) σM
  have hfix_μ_of_mem : ∀ σ ∈ TauCeti.inertiaSubgroup L,
      ∀ ζ : rootsOfUnity p M, restrictRootsOfUnity (σ.restrictNormal M).toAlgHom p ζ = ζ := by
    intro σ hσ ζ
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    have hpow : (((ζ : Mˣ) : M) : Ω) ^ p = 1 := by
      have h1 : (ζ : Mˣ) ^ p = 1 := (mem_rootsOfUnity p _).mp ζ.2
      have h2 : (((((ζ : Mˣ) ^ p : Mˣ) : M) : Ω)) = 1 := by rw [h1]; simp
      simpa [Units.val_pow_eq_pow_val] using h2
    have hfix := TauCeti.apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hcop_char hpow
    have hcomm := σ.restrictNormal_commutes M ((ζ : Mˣ) : M)
    exact hcomm.trans hfix
  have hpow_p : ∀ g : localInertiaImage L E p, g ^ p = 1 := by
    intro g
    obtain ⟨σ, hσ, hσeq⟩ := (mem_localInertiaImage_iff E p g.1).mp g.2
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro Q
    obtain ⟨P, rfl⟩ := e_tor.surjective Q
    let σM : Gal(M/L) := σ.restrictNormal M
    let fσ : Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ) →ₗ[ℤ]
        Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ) :=
      TauCeti.torsionByMap (p : ℤ)
        (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap
    have hfp : (fσ ^ p) P = P :=
      @tate_torsionByMap_pow_eq_self L N_L (TauCeti.normalizedNormedField_completeSpace L)
        (TauCeti.normalizedNormedField_isUltrametricDist L) M N_M hNA_LM
        (TauCeti.algebraicExtensionNormedField_completeSpace L M)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist L M) _
        q hq p σM (hcont_of_gal σM) (hfix_μ_of_mem σ hσ) P
    have hact : ∀ k : ℕ,
        (Multiplicative.toAdd ((E.modPGaloisRep L p σ) ^ k)) (e_tor P) = e_tor ((fσ ^ k) P) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', toAdd_mul, AddAut.add_apply, ih, pow_succ', mul_apply_eq_comp]
        apply Subtype.ext
        change ((Multiplicative.toAdd (E.modPGaloisRep L p σ) (e_tor ((fσ ^ k) P)) :
          E.torsionPoints L p) : (E.baseChange Ω).toAffine.Point) = f_M ((fσ ((fσ ^ k) P)).1)
        rw [WeierstrassCurve.coe_modPGaloisRep_apply, TauCeti.coe_torsionByMap_apply]
        have hcomm : σ.toAlgHom.comp M.val = M.val.comp σM.toAlgHom := by
          ext x
          exact (σ.restrictNormal_commutes M x).symm
        change WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
            (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val ((fσ ^ k) P).1) =
          WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val
            (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom ((fσ ^ k) P).1)
        rw [WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map, hcomm]
    have h1 := hact p
    rw [hfp, hσeq] at h1
    simpa [Subgroup.coe_pow] using h1
  have _ : Finite (localInertiaImage L E p) := by
    have _ : Finite (AddAut (E.torsionPoints L p)) := by
      have : Finite (E.torsionPoints L p → E.torsionPoints L p) := inferInstance
      exact Finite.of_injective (fun f : AddAut (E.torsionPoints L p) ↦ (f : _ → _))
        (fun f g h ↦ DFunLike.ext' h)
    have _ : Finite (Multiplicative (AddAut (E.torsionPoints L p))) :=
      Finite.of_equiv (AddAut (E.torsionPoints L p)) Multiplicative.ofAdd
    exact inferInstance
  have hdvd_iff_nontriv : p ∣ Nat.card (localInertiaImage L E p) ↔
      ∃ σ ∈ TauCeti.inertiaSubgroup L, E.modPGaloisRep L p σ ≠ 1 := by
    constructor
    · intro hdvd
      have hgt : 1 < Nat.card (localInertiaImage L E p) :=
        lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.card_pos) hdvd)
      obtain ⟨g, hgne⟩ : ∃ x : localInertiaImage L E p, x ≠ 1 := by
        by_contra h
        push Not at h
        have _ : Unique (localInertiaImage L E p) := ⟨⟨1⟩, h⟩
        have h1 : Nat.card (localInertiaImage L E p) = 1 := Nat.card_unique
        omega
      obtain ⟨σ, hσ, hσeq⟩ := (mem_localInertiaImage_iff E p g.1).mp g.2
      refine ⟨σ, hσ, fun h1 ↦ hgne (Subtype.ext ?_)⟩
      simpa [h1] using hσeq.symm
    · rintro ⟨σ, hσ, hne⟩
      let g : localInertiaImage L E p :=
        ⟨E.modPGaloisRep L p σ, (mem_localInertiaImage_iff E p _).mpr ⟨σ, hσ, rfl⟩⟩
      have hgne : g ≠ 1 := fun h1 ↦ hne (congrArg Subtype.val h1)
      have hord_dvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hpow_p g)
      have hord_eq : orderOf g = p :=
        (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left (by
          intro h1; exact hgne (orderOf_eq_one_iff.mp h1))
      have hdvd := orderOf_dvd_natCard g
      rwa [hord_eq] at hdvd
  rw [hdvd_iff_nontriv]
  constructor
  · rintro ⟨σ, hσ, hne⟩ hdvd_val
    obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer L
    have hπ_val : TauCeti.normalizedValuation L π = Multiplicative.ofAdd 1 :=
      (TauCeti.isUniformizer_def π).mp hπ
    obtain ⟨m, hm⟩ := hdvd_val
    let q_unit : Lˣ := q * π ^ (-(p * m : ℤ))
    have hqu_mem : q_unit ∈ TauCeti.unitFiltration L 0 := by
      have hval := TauCeti.mul_zpow_neg_mem_unitFiltration_zero hπ_val q
      rwa [hm] at hval
    have hchar_ndvd :
        ¬ ringChar (IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ∣ p := by
      intro hd
      apply hp_res
      obtain ⟨c, hc⟩ := hd
      rw [hc, Nat.cast_mul, ringChar.Nat.cast_ringChar, zero_mul]
    let π_Ω : Ωˣ := Units.map (algebraMap L Ω : L →* Ω) π
    let w : Ωˣ := u_Ω * π_Ω ^ (-m)
    have hw_pow : (w : Ω) ^ p = algebraMap L Ω (q_unit : L) := by
      have hwu : w ^ p = Units.map (algebraMap L Ω : L →* Ω) q_unit := by
        calc w ^ p = u_Ω ^ p * (π_Ω ^ (-m)) ^ p := mul_pow _ _ _
          _ = Units.map (algebraMap L Ω : L →* Ω) q * π_Ω ^ (-(p * m : ℤ)) := by
                rw [hu_Ω, ← zpow_natCast (π_Ω ^ (-m)), ← zpow_mul]
                congr 2; ring
          _ = Units.map (algebraMap L Ω : L →* Ω) q_unit := by
                simp [q_unit, π_Ω]
      exact congrArg Units.val hwu
    have hw_mem : (w : Ω) ∈ TauCeti.maximalUnramifiedExtension L Ω :=
      TauCeti.mem_maximalUnramifiedExtension_of_pow_eq hchar_ndvd hqu_mem hw_pow
    have hσw : σ.toAlgHom (w : Ω) = (w : Ω) := (TauCeti.mem_inertiaSubgroup_iff.mp hσ) _ hw_mem
    have hσπ : σ.toAlgHom (π_Ω : Ω) = (π_Ω : Ω) := σ.commutes (π : L)
    have hσu : σ.toAlgHom (u_Ω : Ω) = (u_Ω : Ω) := by
      have huw : (u_Ω : Ω) = (w : Ω) * (π_Ω : Ω) ^ m := by
        have : u_Ω = w * π_Ω ^ m := by dsimp [w]; group
        exact_mod_cast congrArg Units.val this
      rw [huw, map_mul, map_zpow₀, hσw, hσπ]
    let σM : Gal(M/L) := σ.restrictNormal M
    have hσM_u : Units.map (σM.toAlgHom : M →* M) u_M = u_M := by
      apply Units.ext
      apply Subtype.ext
      have hcomm := σ.restrictNormal_commutes M (u_M : M)
      exact hcomm.trans hσu
    have hfix_M : ∀ P : Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ),
        TauCeti.torsionByMap (p : ℤ)
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap P =
          P := fun P ↦
      @tate_torsionByMap_eq_self_of_fix_u_and_μ L N_L
        (TauCeti.normalizedNormedField_completeSpace L)
        (TauCeti.normalizedNormedField_isUltrametricDist L) M N_M hNA_LM
        (TauCeti.algebraicExtensionNormedField_completeSpace L M)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist L M) _
        q hq p u_M hu_M σM (hcont_of_gal σM) (hfix_μ_of_mem σ hσ) hσM_u P
    apply hne
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro Q
    obtain ⟨P, rfl⟩ := e_tor.surjective Q
    apply Subtype.ext
    change ((Multiplicative.toAdd (E.modPGaloisRep L p σ) (e_tor P) : E.torsionPoints L p) :
      (E.baseChange Ω).toAffine.Point) = f_M P.1
    rw [WeierstrassCurve.coe_modPGaloisRep_apply]
    have hcomm : σ.toAlgHom.comp M.val = M.val.comp σM.toAlgHom := by
      ext x; exact (σ.restrictNormal_commutes M x).symm
    change WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val P.1) = f_M P.1
    rw [WeierstrassCurve.Affine.Point.map_map, hcomm, ← WeierstrassCurve.Affine.Point.map_map]
    have hp_eq := congrArg Subtype.val (hfix_M P)
    rw [TauCeti.coe_torsionByMap_apply] at hp_eq
    exact congrArg f_M hp_eq
  · intro hndvd
    obtain ⟨σ, hσ, hσu⟩ :=
      exists_inertia_ne_of_not_dvd_normalizedValuation hp hp_res q hndvd hu_Ω
    refine ⟨σ, hσ, fun h1 ↦ ?_⟩
    let σM : Gal(M/L) := σ.restrictNormal M
    let P₀ := @TauCeti.tateDivisionPoint L N_L (TauCeti.normalizedNormedField_completeSpace L)
      (TauCeti.normalizedNormedField_isUltrametricDist L) M N_M hNA_LM
      (TauCeti.algebraicExtensionNormedField_completeSpace L M)
      (TauCeti.algebraicExtensionNormedField_isUltrametricDist L M) _ q hq p u_M hu_M
    have hfix_eP₀ : (Multiplicative.toAdd (E.modPGaloisRep L p σ)) (e_tor P₀) = e_tor P₀ := by
      rw [h1, toAdd_one, AddAut.zero_apply]
    have hfix_P₀ : (TauCeti.torsionByMap (p : ℤ)
        (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap) P₀ =
        P₀ := by
      apply Subtype.ext
      rw [TauCeti.coe_torsionByMap_apply]
      apply hf_inj
      have hcomm : σ.toAlgHom.comp M.val = M.val.comp σM.toAlgHom := by
        ext x; exact (σ.restrictNormal_commutes M x).symm
      have hval := congrArg Subtype.val hfix_eP₀
      rw [WeierstrassCurve.coe_modPGaloisRep_apply] at hval
      change f_M (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom P₀.1) =
        f_M P₀.1
      dsimp only [f_M]
      rw [WeierstrassCurve.Affine.Point.map_map, ← hcomm, ← WeierstrassCurve.Affine.Point.map_map]
      exact hval
    have hσM_u : Units.map (σM.toAlgHom : M →* M) u_M = u_M :=
      (@TauCeti.torsionByMap_tateDivisionPoint_eq_self_iff L N_L
        (TauCeti.normalizedNormedField_completeSpace L)
        (TauCeti.normalizedNormedField_isUltrametricDist L) M N_M hNA_LM
        (TauCeti.algebraicExtensionNormedField_completeSpace L M)
        (TauCeti.algebraicExtensionNormedField_isUltrametricDist L M) _
        q hq p σM.toAlgHom (hcont_of_gal σM) u_M hu_M).mp hfix_P₀
    have hcomm_u := σ.restrictNormal_commutes M (u_M : M)
    have hu_eq : σ.toAlgHom (u_Ω : Ω) = (u_Ω : Ω) := by
      have h1' : (σM (u_M : M) : Ω) = (u_M : M) :=
        congrArg (fun x : Mˣ ↦ ((x : M) : Ω)) hσM_u
      exact hcomm_u.symm.trans h1'
    exact hσu hu_eq

private lemma dvd_natCard_localInertiaImage_baseChange_iff
    {F L : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
    [DecidableEq (AlgebraicClosure L)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hdeg : Module.finrank F L ∣ 2) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ Nat.card (localInertiaImage F W p) ↔
      p ∣ Nat.card (localInertiaImage L (W.baseChange L) p) := by
  have _ : Normal F L := normal_of_finrank_dvd_two hdeg
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let ι_L : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι_L.toAlgebra
  have _ : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq' ι_L.comp_algebraMap.symm
  have _ : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  let e_alg : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L := by
    let f : AlgebraicClosure F →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
    have hsurj : Function.Surjective f := by
      intro y
      have hy_int : IsIntegral L y := Algebra.IsIntegral.isIntegral y
      have _ : IsAlgClosed f.fieldRange := by
        let e_fr : AlgebraicClosure F ≃ₐ[L] f.fieldRange := AlgEquiv.ofInjectiveField f
        exact IsAlgClosed.of_ringEquiv (AlgebraicClosure F) f.fieldRange e_fr.toRingEquiv
      have hy_int' : IsIntegral f.fieldRange y := IsIntegral.tower_top hy_int
      have hdeg_eq : (minpoly f.fieldRange y).degree = 1 :=
        IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy_int')
      have hdeg1 : (minpoly f.fieldRange y).natDegree = 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
      have hmem : y ∈ f.fieldRange := by
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one (le_of_eq hdeg_eq)
        have hmon := minpoly.monic hy_int'
        have h1 : (minpoly f.fieldRange y).coeff 1 = 1 := by
          rw [← hdeg1]; exact hmon.leadingCoeff
        have hroot := minpoly.aeval f.fieldRange y
        rw [hlin, h1, Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X,
          Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hroot
        rw [hroot]
        exact f.fieldRange.neg_mem ((minpoly f.fieldRange y).coeff 0).2
      exact hmem
    exact AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  let emb : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F :=
    { toFun := fun τ ↦ (e_alg.trans (τ.trans e_alg.symm)).restrictScalars F
      map_one' := AlgEquiv.ext fun x ↦ by
        change e_alg.symm ((1 : Gal(AlgebraicClosure L/L)) (e_alg x)) =
          (1 : Gal(AlgebraicClosure F/F)) x
        simp
      map_mul' := fun τ₁ τ₂ ↦ AlgEquiv.ext fun x ↦ by
        change e_alg.symm ((τ₁ * τ₂).toAlgHom (e_alg x)) =
          e_alg.symm (τ₁.toAlgHom (e_alg (e_alg.symm (τ₂.toAlgHom (e_alg x)))))
        simp
        rfl }
  let L_img : IntermediateField F (AlgebraicClosure F) := ι_L.fieldRange
  let e_L : L ≃ₐ[F] L_img := AlgEquiv.ofInjectiveField ι_L
  have _ : FiniteDimensional F L_img := Module.Finite.equiv e_L.toLinearEquiv
  have _ : Normal F L_img := Normal.of_algEquiv e_L
  have _ : IsGalois F L_img := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let res : TauCeti.inertiaSubgroup F →* Gal(L_img/F) :=
    (AlgEquiv.restrictNormalHom L_img).comp (TauCeti.inertiaSubgroup F).subtype
  let H : Subgroup (TauCeti.inertiaSubgroup F) := res.ker
  have hH_idx : H.index ∣ 2 := by
    have hidx_eq : H.index = Nat.card res.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv
    have hdvd1 : Nat.card res.range ∣ Nat.card Gal(L_img/F) :=
      Subgroup.card_subgroup_dvd_card res.range
    have hcard_gal : Nat.card Gal(L_img/F) = Module.finrank F L := by
      rw [IsGalois.card_aut_eq_finrank F L_img, e_L.toLinearEquiv.finrank_eq]
    rw [hidx_eq]
    exact dvd_trans hdvd1 (hcard_gal ▸ hdeg)
  have hmem_H_iff : ∀ σ : TauCeti.inertiaSubgroup F,
      σ ∈ H ↔ ∀ x : L, σ.1.toAlgHom (ι_L x) = ι_L x := by
    intro σ
    constructor
    · intro hσ x
      have hres : σ.1.restrictNormal L_img = 1 := hσ
      have hcomm := σ.1.restrictNormal_commutes L_img (e_L x)
      rw [hres, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    · intro hfix
      change σ.1.restrictNormal L_img = 1
      apply AlgEquiv.ext
      rintro ⟨y, ⟨x, rfl⟩⟩
      apply Subtype.ext
      have hcomm := σ.1.restrictNormal_commutes L_img ⟨ι_L x, ⟨x, rfl⟩⟩
      exact hcomm.trans (hfix x)
  let k_F := IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer
  let k_L := IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer
  have _ : Module.Finite k_F k_L := Module.Finite.of_finite
  set d : ℕ := TauCeti.inertiaDegree F L
  have hd_pos : 0 < d := TauCeti.inertiaDegree_pos
  have hcard_kL : Nat.card k_L = Nat.card k_F ^ d := by
    rw [show d = Module.finrank k_F k_L from TauCeti.inertiaDegree_def F L]
    exact Module.natCard_eq_pow_finrank (K := k_F) (V := k_L)
  have hpow_iter : ∀ (x : AlgebraicClosure F) (m : ℕ),
      x ^ m = x → ∀ k : ℕ, 0 < k → x ^ m ^ k = x := by
    intro x m hx k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k' =>
        rw [pow_succ, pow_mul, ih (Nat.succ_pos k'), hx]
  have hemb_mem_I : ∀ τ ∈ TauCeti.inertiaSubgroup L, emb τ ∈ TauCeti.inertiaSubgroup F := by
    intro τ hτ
    rw [TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
    intro x f hf hx
    have hx_d : x ^ (Nat.card k_F ^ f) ^ d = x := hpow_iter x (Nat.card k_F ^ f) hx d hd_pos
    have hx_L : (e_alg x) ^ Nat.card k_L ^ f = e_alg x := by
      rw [hcard_kL, ← pow_mul, mul_comm d f, pow_mul, ← map_pow, hx_d]
    have hτx : τ.toAlgHom (e_alg x) = e_alg x :=
      TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ (e_alg x) f hf hx_L
    change e_alg.symm (τ.toAlgHom (e_alg x)) = x
    rw [hτx, e_alg.symm_apply_apply]
  have hemb_mem_H : ∀ τ (hτ : τ ∈ TauCeti.inertiaSubgroup L),
      (⟨emb τ, hemb_mem_I τ hτ⟩ : TauCeti.inertiaSubgroup F) ∈ H := by
    intro τ hτ
    rw [hmem_H_iff]
    intro x
    change e_alg.symm (τ.toAlgHom (e_alg (algebraMap L (AlgebraicClosure F) x))) =
      algebraMap L (AlgebraicClosure F) x
    rw [e_alg.commutes, τ.toAlgHom.commutes, e_alg.symm.commutes]
  have hH_surj_emb : ∀ σ ∈ H, ∃ τ ∈ TauCeti.inertiaSubgroup L, emb τ = σ.1 := by
    intro σ hσ
    have hfix : ∀ x : L, σ.1.toAlgHom (algebraMap L (AlgebraicClosure F) x) =
        algebraMap L (AlgebraicClosure F) x := (hmem_H_iff σ).mp hσ
    let σ_L : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F :=
      { σ.1.toRingEquiv with commutes' := hfix }
    let τ : Field.absoluteGaloisGroup L := e_alg.symm.trans (σ_L.trans e_alg)
    have hτ_mem : τ ∈ TauCeti.inertiaSubgroup L := by
      rw [TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
      intro y f hf hy
      have hy' : (e_alg.symm y) ^ Nat.card k_F ^ (d * f) = e_alg.symm y := by
        rw [← map_pow, pow_mul, ← hcard_kL, hy]
      have hσy : σ.1.toAlgHom (e_alg.symm y) = e_alg.symm y :=
        TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp σ.2 (e_alg.symm y) (d * f)
          (mul_ne_zero (Nat.ne_of_gt hd_pos) hf) hy'
      change e_alg (σ.1.toAlgHom (e_alg.symm y)) = y
      rw [hσy, e_alg.apply_symm_apply]
    refine ⟨τ, hτ_mem, AlgEquiv.ext fun x ↦ ?_⟩
    change e_alg.symm (e_alg (σ.1.toAlgHom (e_alg.symm (e_alg x)))) = σ.1.toAlgHom x
    rw [e_alg.symm_apply_apply, e_alg.symm_apply_apply]
  have heq : W.toAffine.baseChange (AlgebraicClosure L) =
      ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine := by
    change W.toAffine.map (algebraMap F (AlgebraicClosure L)) =
      ((W.map (algebraMap F L)).map (algebraMap L (AlgebraicClosure L))).toAffine
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq F L (AlgebraicClosure L)]
  let f_pt : (W.baseChange (AlgebraicClosure F)).toAffine.Point →+
      ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point :=
    (pointCast heq).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (e_alg.toAlgHom.restrictScalars F))
  have hf_inj : Function.Injective f_pt :=
    (pointCast heq).injective.comp
      (WeierstrassCurve.Affine.Point.map_injective (e_alg.toAlgHom.restrictScalars F))
  let hmap : W.torsionPoints F p →+ (W.baseChange L).torsionPoints L p :=
    { toFun := fun P ↦ ⟨f_pt P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_pt)
      map_add' := fun P Q ↦ Subtype.ext (map_add f_pt P.1 Q.1) }
  have hmap_inj : Function.Injective hmap := fun P Q h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hcard1 : Nat.card (W.torsionPoints F p) = p ^ 2 := natCard_torsionPoints_eq W hp.ne_zero
  have hcard2 : Nat.card ((W.baseChange L).torsionPoints L p) = p ^ 2 :=
    natCard_torsionPoints_eq (W.baseChange L) hp.ne_zero
  have _ : Finite (W.torsionPoints F p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite ((W.baseChange L).torsionPoints L p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero 2 hp.ne_zero)
  let e_tor : W.torsionPoints F p ≃+ (W.baseChange L).torsionPoints L p :=
    AddEquiv.ofBijective hmap (hmap_inj.bijective_of_nat_card_le (by rw [hcard1, hcard2]))
  let ϕ : Multiplicative (AddAut (W.torsionPoints F p)) ≃*
      Multiplicative (AddAut ((W.baseChange L).torsionPoints L p)) :=
    { toFun := fun ψ ↦
        Multiplicative.ofAdd (e_tor.symm.trans ((Multiplicative.toAdd ψ).trans e_tor))
      invFun := fun ψ ↦
        Multiplicative.ofAdd (e_tor.trans ((Multiplicative.toAdd ψ).trans e_tor.symm))
      left_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      right_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      map_mul' := fun ψ₁ ψ₂ ↦ by
        apply Multiplicative.toAdd.injective; ext x; simp [AddAut.add_def] }
  have hcast : ∀ (τ : Field.absoluteGaloisGroup L)
      (R : (W.baseChange (AlgebraicClosure F)).toAffine.Point),
      WeierstrassCurve.Affine.Point.map τ.toAlgHom (f_pt R) =
        f_pt (WeierstrassCurve.Affine.Point.map (emb τ).toAlgHom R) := by
    intro τ R
    have hcomm : (τ.toAlgHom.restrictScalars F).comp (e_alg.toAlgHom.restrictScalars F) =
        (e_alg.toAlgHom.restrictScalars F).comp (emb τ).toAlgHom := by
      ext x
      change τ.toAlgHom (e_alg x) = e_alg (e_alg.symm (τ.toAlgHom (e_alg x)))
      rw [e_alg.apply_symm_apply]
    have hmap_cast : ∀ Q : (W.toAffine.baseChange (AlgebraicClosure L)).Point,
        WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine) τ.toAlgHom
          (pointCast heq Q) =
          pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
            (τ.toAlgHom.restrictScalars F) Q) := by
      intro Q
      cases Q with
      | zero => cases heq; rfl
      | some h => cases heq; rfl
    change WeierstrassCurve.Affine.Point.map τ.toAlgHom
        (pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
          (e_alg.toAlgHom.restrictScalars F) R)) =
      pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
        (e_alg.toAlgHom.restrictScalars F)
        (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (emb τ).toAlgHom R))
    rw [hmap_cast, WeierstrassCurve.Affine.Point.map_map,
      WeierstrassCurve.Affine.Point.map_map, hcomm]
  have hintertwine : ∀ τ : Field.absoluteGaloisGroup L,
      ϕ (W.modPGaloisRep F p (emb τ)) = (W.baseChange L).modPGaloisRep L p τ := by
    intro τ
    apply Multiplicative.toAdd.injective
    ext Q
    obtain ⟨P, rfl⟩ := e_tor.surjective Q
    simp only [ϕ, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply]
    change f_pt ((Multiplicative.toAdd (W.modPGaloisRep F p (emb τ)) P : W.torsionPoints F p) :
      (W.baseChange (AlgebraicClosure F)).toAffine.Point) =
      ((Multiplicative.toAdd ((W.baseChange L).modPGaloisRep L p τ) (e_tor P) :
        (W.baseChange L).torsionPoints L p) :
        ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point)
    rw [WeierstrassCurve.coe_modPGaloisRep_apply, WeierstrassCurve.coe_modPGaloisRep_apply]
    exact (hcast τ P.1).symm
  let φ := (W.modPGaloisRep F p).comp (TauCeti.inertiaSubgroup F).subtype
  have hloc_eq : localInertiaImage F W p = φ.range := by
    ext g
    rw [mem_localInertiaImage_iff]
    simp [φ]
  have _ : Finite φ.range := by
    have _ : Finite (AddAut (W.torsionPoints F p)) := by
      have : Finite (W.torsionPoints F p → W.torsionPoints F p) := inferInstance
      exact Finite.of_injective (fun f : AddAut (W.torsionPoints F p) ↦ (f : _ → _))
        (fun f g h ↦ DFunLike.ext' h)
    have _ : Finite (Multiplicative (AddAut (W.torsionPoints F p))) :=
      Finite.of_equiv (AddAut (W.torsionPoints F p)) Multiplicative.ofAdd
    exact inferInstance
  have hH_range : (φ.comp H.subtype).range.map ϕ.toMonoidHom =
      localInertiaImage L (W.baseChange L) p := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range,
      MonoidHom.comp_apply, Subgroup.coe_subtype, mem_localInertiaImage_iff]
    constructor
    · rintro ⟨x, ⟨⟨σ, hσH⟩, rfl⟩, rfl⟩
      obtain ⟨τ, hτ, hτ_eq⟩ := hH_surj_emb σ hσH
      refine ⟨τ, hτ, ?_⟩
      change (W.baseChange L).modPGaloisRep L p τ = ϕ (W.modPGaloisRep F p σ.1)
      rw [← hτ_eq, hintertwine τ]
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨W.modPGaloisRep F p (emb τ),
        ⟨⟨⟨emb τ, hemb_mem_I τ hτ⟩, hemb_mem_H τ hτ⟩, rfl⟩, hintertwine τ⟩
  rw [hloc_eq, dvd_natCard_range_iff_of_index_dvd_two H hH_idx φ hp hp5, ← hH_range]
  have hcard_map : Nat.card ((φ.comp H.subtype).range.map ϕ.toMonoidHom) =
      Nat.card (φ.comp H.subtype).range :=
    (Nat.card_congr (ϕ.subgroupMap (φ.comp H.subtype).range).toEquiv).symm
  rw [hcard_map]

private lemma dvd_natCard_localInertiaImage_of_not_hasPotentialGoodReduction
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hnpg : ¬ W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer) :
    p ∣ Nat.card (localInertiaImage F W p) ↔
      ¬ (p : ℤ) ∣ Multiplicative.toAdd (TauCeti.normalizedValuation F
        (Units.mk0 W.j (fun hj0 ↦ hnpg (by
          rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j, hj0]
          exact ⟨0, map_zero _⟩)))) := by
  let _ : NormedField F := TauCeti.normalizedNormedField F
  have _ : CompleteSpace F := TauCeti.normalizedNormedField_completeSpace F
  have _ : IsUltrametricDist F := TauCeti.normalizedNormedField_isUltrametricDist F
  have hj_gt : 1 < ‖W.j‖ := by
    have hnotint : ¬ W.j ∈ (ValuativeRel.valuation F).integer := by
      intro hmem
      exact hnpg
        ((WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j _).mpr ⟨⟨W.j, hmem⟩, rfl⟩)
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, not_le] at hnotint
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast hnotint
  have hj0 : W.j ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hj_gt; linarith
  have hj1728 : W.j ≠ 1728 := by
    intro h1728
    apply hnpg
    rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j, h1728]
    exact ⟨1728, map_ofNat _ 1728⟩
  let q : Fˣ := TauCeti.tateParameterOfJ W.j hj_gt
  have hq : ‖(q : F)‖ < 1 := TauCeti.norm_tateParameterOfJ_lt_one W.j hj_gt
  let E_tate := TauCeti.tateCurveAt q hq
  have _ : E_tate.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  have hj_eq : E_tate.j = W.j := TauCeti.j_tateCurveAt_tateParameterOfJ W.j hj_gt
  have hnorm_q : ‖(q : F)‖ = ‖W.j‖⁻¹ := TauCeti.norm_tateParameterOfJ W.j hj_gt
  have hord_q : Multiplicative.toAdd (TauCeti.normalizedValuation F q) =
      -Multiplicative.toAdd (TauCeti.normalizedValuation F (Units.mk0 W.j hj0)) := by
    have h1 := TauCeti.normalizedAbsoluteValue_apply_ne_zero (q : F) q.ne_zero
    have h2 := TauCeti.normalizedAbsoluteValue_apply_ne_zero W.j hj0
    rw [TauCeti.normalizedNormedField_norm_def, TauCeti.normalizedNormedField_norm_def] at hnorm_q
    have hq_nn : TauCeti.normalizedAbsoluteValue F (q : F) =
        (TauCeti.normalizedAbsoluteValue F W.j)⁻¹ := by
      exact_mod_cast hnorm_q
    rw [h1, h2, ← zpow_neg] at hq_nn
    have hbase :
        1 < (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) : ℝ) := by
      have hcard_gt :
          1 < Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) :=
        Finite.one_lt_card
      exact_mod_cast hcard_gt
    have hreal :
        ((Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) : ℝ) ^
          (-Multiplicative.toAdd (TauCeti.normalizedValuation F (Units.mk0 (q : F) q.ne_zero)))) =
        ((Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) : ℝ) ^
          (-(-Multiplicative.toAdd (TauCeti.normalizedValuation F (Units.mk0 W.j hj0))))) := by
      have hcoe := congrArg (NNRat.cast (K := ℝ)) hq_nn
      simpa using hcoe
    have hexp := StrictMono.injective (zpow_right_strictMono₀ hbase) hreal
    simp only [Units.mk0_val, neg_neg] at hexp
    omega
  rcases WeierstrassCurve.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      E_tate (Ω := SeparableClosure F) (hj_eq ▸ hj0) (hj_eq ▸ hj1728) W hj_eq.symm with
      ⟨C, hC⟩ | ⟨L, hquad, C, hC⟩
  · have hcard_eq : Nat.card (localInertiaImage F W p) =
        Nat.card (localInertiaImage F E_tate p) := by
      rw [← hC, natCard_localInertiaImage_smul]
    rw [hcard_eq, dvd_natCard_localInertiaImage_tateCurveAt_iff hp hp_res q hq, hord_q, dvd_neg]
  · have _ : FiniteDimensional F L :=
      Module.finite_of_finrank_pos
        (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]; norm_num)
    let _ : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel F L
    let _ : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology F L
    have _ : ValuativeExtension F L := TauCeti.algebraicExtension_valuativeExtension F L
    have _ : IsNonarchimedeanLocalField L := TauCeti.finiteExtension_isNonarchimedeanLocalField F L
    let _ : DecidableEq (AlgebraicClosure L) := Classical.decEq _
    have hdeg : Module.finrank F L ∣ 2 := by
      rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]
    rw [dvd_natCard_localInertiaImage_baseChange_iff W hdeg hp hp5]
    obtain ⟨C', hC'⟩ := WeierstrassCurve.exists_smul_quadraticTwist_baseChange_eq L E_tate
    have hW_iso : (C' * C.map (algebraMap F L)) • W.baseChange L = E_tate.baseChange L := by
      rw [mul_smul,
        show C.map (algebraMap F L) • W.baseChange L = (C • W).baseChange L from
          WeierstrassCurve.map_variableChange W C (algebraMap F L),
        hC, hC']
    have hcard_iso : Nat.card (localInertiaImage L (W.baseChange L) p) =
        Nat.card (localInertiaImage L (E_tate.baseChange L) p) := by
      rw [← hW_iso, natCard_localInertiaImage_smul]
    let N_ext : NormedField L := TauCeti.algebraicExtensionNormedField F L
    have hC_ext : @CompleteSpace L N_ext.toUniformSpace :=
      TauCeti.algebraicExtensionNormedField_completeSpace F L
    have hU_ext : @IsUltrametricDist L N_ext.toDist :=
      TauCeti.algebraicExtensionNormedField_isUltrametricDist F L
    let hNA_ext : @NormedAlgebra F L (TauCeti.normalizedNormedField F)
        N_ext.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
      { norm_smul_le := fun r x ↦ by
          let _ : NormedField L := N_ext
          rw [Algebra.smul_def, norm_mul,
            TauCeti.algebraicExtensionNormedField_norm_algebraMap,
            TauCeti.normalizedNormedField_norm_def] }
    let q_L : Lˣ := Units.map (algebraMap F L : F →* L) q
    have hq_ext : @Norm.norm L N_ext.toNorm (q_L : L) < 1 := by
      change @Norm.norm L N_ext.toNorm (algebraMap F L (q : F)) < 1
      rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap,
        ← TauCeti.normalizedNormedField_norm_def]
      exact hq
    have hq_norm : @Norm.norm L (TauCeti.normalizedNormedField L).toNorm (q_L : L) < 1 := by
      rw [TauCeti.normalizedNormedField_norm_def]
      have hvalF : (ValuativeRel.valuation F) (q : F) < 1 := by
        rw [← TauCeti.normalizedAbsoluteValue_lt_one_iff]
        rw [TauCeti.normalizedNormedField_norm_def] at hq
        exact_mod_cast hq
      have hvalL : (ValuativeRel.valuation L) (q_L : L) < 1 :=
        (ValuativeExtension.valuation_algebraMap_lt_one_iff (q : F)).mpr hvalF
      have habsL : TauCeti.normalizedAbsoluteValue L (q_L : L) < 1 :=
        (TauCeti.normalizedAbsoluteValue_lt_one_iff (q_L : L)).mpr hvalL
      exact_mod_cast habsL
    have hbase_tate : E_tate.baseChange L =
        @TauCeti.tateCurveAt L (TauCeti.normalizedNormedField L).toNormedCommRing
          (TauCeti.normalizedNormedField_completeSpace L)
          (TauCeti.normalizedNormedField_isUltrametricDist L) q_L hq_norm := by
      have hbc := @TauCeti.baseChange_tateCurveAt F L (TauCeti.normalizedNormedField F) N_ext
        hNA_ext (TauCeti.normalizedNormedField_completeSpace F)
        (TauCeti.normalizedNormedField_isUltrametricDist F) hC_ext hU_ext q hq
      have hEq := tateCurveAt_algebraicExtension_eq_normalized (F := F) (L := L) q_L
        hq_ext hq_norm
      dsimp only at hEq
      exact hbc.trans hEq
    have hp_res_L : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer) ≠ 0 := by
      let k_F := IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer
      let k_L := IsLocalRing.ResidueField ↥(ValuativeRel.valuation L).integer
      intro h0
      apply hp_res
      apply (algebraMap k_F k_L).injective
      simpa [map_natCast] using h0
    rw [hcard_iso, hbase_tate,
      dvd_natCard_localInertiaImage_tateCurveAt_iff hp hp_res_L q_L hq_norm,
      TauCeti.toAdd_normalizedValuation_algebraMap q, hord_q]
    have he_dvd : TauCeti.ramificationIndex F L ∣ 2 := by
      have hmul := TauCeti.ramificationIndex_mul_inertiaDegree F L
      rw [Algebra.IsQuadraticExtension.finrank_eq_two F L] at hmul
      exact ⟨TauCeti.inertiaDegree F L, hmul.symm⟩
    have hp_not_dvd_e : ¬ (p : ℤ) ∣ (TauCeti.ramificationIndex F L : ℤ) := by
      intro hd
      have hd_nat : p ∣ TauCeti.ramificationIndex F L := Int.ofNat_dvd.mp hd
      exact absurd (Nat.le_of_dvd (by norm_num) (dvd_trans hd_nat he_dvd)) (by omega)
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rw [mul_neg, dvd_neg, hp_int.dvd_mul]
    simp [hp_not_dvd_e]

/-- **Freitas–Siksek Lemma 3.4**: at a prime `v ∤ p` (`p ≥ 5`), `p` divides
`Nat.card (W.modPInertiaImage v p)` if and only if `W` does not have potential good reduction at
`v` and `p` does not divide `(v.valuation K).ord W.j`. -/
theorem inertia_dvd_iff_potentialMultiplicative
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    p ∣ Nat.card (W.modPInertiaImage v p) ↔
      (¬ W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal) ∧
        ¬ (p : ℤ) ∣ (v.valuation K).ord W.j) := by
  by_cases hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal)
  · simp [hpg, not_dvd_inertia_of_hasPotentialGoodReduction_of_prime_ge_five W v hp hp5 hvp hpg]
  · simp only [hpg, not_false_eq_true, true_and]
    let _ : DecidableEq (AlgebraicClosure (v.adicCompletion K)) := Classical.decEq _
    rw [natCard_modPInertiaImage_eq_local W v hp]
    have hnpg_loc : ¬ (W.baseChange (v.adicCompletion K)).HasPotentialGoodReduction
        (ValuativeRel.valuation (v.adicCompletion K)).integer :=
      mt (hasPotentialGoodReduction_adicCompletion_iff W v).mpr hpg
    rw [dvd_natCard_localInertiaImage_of_not_hasPotentialGoodReduction
      (W.baseChange (v.adicCompletion K)) hp hp5
      (natCast_ne_zero_residueField_adicCompletion v hvp) hnpg_loc]
    have hj0 : W.j ≠ 0 := by
      intro h0
      apply hpg
      rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j, h0]
      exact ⟨0, map_zero _⟩
    have hj_loc : (W.baseChange (v.adicCompletion K)).j = algebraMap K (v.adicCompletion K) W.j :=
      WeierstrassCurve.map_j W (algebraMap K (v.adicCompletion K))
    have hord_eq := toAdd_normalizedValuation_adicCompletion_algebraMap v hj0
    have hord_j : Multiplicative.toAdd (TauCeti.normalizedValuation (v.adicCompletion K)
        (Units.mk0 (W.baseChange (v.adicCompletion K)).j (fun h0 ↦ hnpg_loc (by
          rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j, h0]
          exact ⟨0, map_zero _⟩)))) = (v.valuation K).ord W.j := by
      rw [← hord_eq]
      exact congrArg (fun u ↦ Multiplicative.toAdd
        (TauCeti.normalizedValuation (v.adicCompletion K) u)) (Units.ext hj_loc)
    rw [hord_j]

end PaperLib.NumberTheory
