module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclidean
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.AnnihilatorDuality
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.ElementaryStructure
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.GroupStructure
import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.Algebra.TypeTags
import TauCeti.Topology.Circle.AddCircle

/-!
# Structure Theorem for Locally Euclidean Hausdorff LCA Groups

This module proves the Pontryagin--van Kampen structure theorem for locally Euclidean Hausdorff
locally compact abelian groups (**Theorem D.1.4.2**, `(D.1.4.1)`), together with the connected
classification, the no-small-subgroups property, and the existence of a finite-dimensional smooth
real Lie group structure, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `TopologicalGroup.IsLocallyEuclidean.exists_connected_euclidean_prod_torus`: every connected
  locally Euclidean Hausdorff locally compact abelian group is topologically isomorphic to
  $\mathbb{R}^m \times \mathbb{T}^n$ for some $m, n \in \mathbb{N}$.
* `TopologicalGroup.IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete`
  (**Theorem D.1.4.2**, `(D.1.4.1)`): every locally Euclidean Hausdorff LCA group $G$ is
  topologically isomorphic to $\mathbb{R}^m \times \mathbb{T}^n \times D$ with $D$ discrete, and
  `exists_continuousMulEquiv_euclidean_prod_torus_prod_componentQuotient` gives $D = G / G^\circ$.
* `TopologicalGroup.IsLocallyEuclidean.isFiniteDimRealLieGroup`,
  `TopologicalGroup.IsLocallyEuclidean.hasNoSmallSubgroups`: every locally Euclidean Hausdorff
  LCA group admits a finite-dimensional smooth real Lie group structure and has no small
  subgroups.
* `TopologicalGroup.locallyEuclidean_witness_real_prod_circle`,
  `TopologicalGroup.not_isLocallyEuclidean_cantorGroup`: concrete positive and sharpness
  witnesses.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

universe u

/-! ### Section 1: Open Divisible Splitting and Discrete Lattice Rank Helpers -/

section DualityAndSplitting

private def prodContinuousMulEquiv {A B C D : Type*} [Mul A] [TopologicalSpace A]
    [Mul B] [TopologicalSpace B] [Mul C] [TopologicalSpace C] [Mul D] [TopologicalSpace D]
    (e₁ : A ≃ₜ* C) (e₂ : B ≃ₜ* D) : (A × B) ≃ₜ* (C × D) :=
  ContinuousMulEquiv.mk' (e₁.toHomeomorph.prodCongr e₂.toHomeomorph)
    (fun _ _ ↦ Prod.ext (map_mul e₁ _ _) (map_mul e₂ _ _))

@[instance_reducible]
private noncomputable def divisibleByMultiplicative {H : Type*} [CommGroup H]
    (hdiv : ∀ h : H, ∀ k : ℕ, k ≠ 0 → ∃ y : H, y ^ k = h) :
    DivisibleBy (Additive H) ℤ where
  div a n :=
    if hn : n = 0 then 0
    else if 0 ≤ n then
      Additive.ofMul (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose
    else
      -Additive.ofMul (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose
  div_zero a := by simp
  div_cancel {n} a hn := by
    split_ifs with hn0 hnonneg
    · exact absurd hn0 hn
    · have hspec := (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose_spec
      have h1 : (n.natAbs : ℤ) • Additive.ofMul
          (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose = a := by
        rw [natCast_zsmul, ← ofMul_pow, hspec, ofMul_toMul]
      exact (congrArg (· • _) (Int.natAbs_of_nonneg hnonneg).symm).trans h1
    · have hspec := (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose_spec
      push Not at hnonneg
      have hnat : -(n.natAbs : ℤ) = n := by omega
      have h1 : (-(n.natAbs : ℤ)) • (-Additive.ofMul
          (hdiv (Additive.toMul a) n.natAbs (Int.natAbs_ne_zero.mpr hn)).choose) = a := by
        rw [neg_smul, smul_neg, neg_neg, natCast_zsmul, ← ofMul_pow, hspec, ofMul_toMul]
      exact (congrArg (· • _) hnat.symm).trans h1

/-- Splitting of an open divisible subgroup `H : OpenSubgroup G` of a commutative topological
group `G`: `G ≃ₜ* H × (G ⧸ H.toSubgroup)`. -/
private theorem exists_continuousMulEquiv_prod_quotient_of_openSubgroup_divisible
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) (hdiv : ∀ h : H, ∀ k : ℕ, k ≠ 0 → ∃ y : H, y ^ k = h) :
    Nonempty (G ≃ₜ* H × (G ⧸ H.toSubgroup)) := by
  have hBaer : Module.Baer ℤ (Additive H) :=
    @Module.Baer.of_divisible (Additive H) _ (divisibleByMultiplicative hdiv)
  obtain ⟨rAdd, hrAdd⟩ := hBaer.extension_property_addMonoidHom
    H.toSubgroup.toAddSubgroup.subtype
    (fun a b hab ↦ Additive.ofMul.injective (Subtype.ext (Additive.toMul.injective hab)))
    (AddMonoidHom.id (Additive H))
  let r : G →* H :=
    { toFun g := Additive.toMul (rAdd (Additive.ofMul g))
      map_one' := by simp
      map_mul' g₁ g₂ := by
        change Additive.toMul (rAdd (Additive.ofMul g₁ + Additive.ofMul g₂)) = _
        rw [map_add, toMul_add] }
  have hr_coe : ∀ h : H, r (h : G) = h := fun h ↦
    congrArg Additive.toMul (DFunLike.congr_fun hrAdd (Additive.ofMul h))
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hW_nhds : (fun g : G ↦ g₀⁻¹ * g) ⁻¹' (H : Set G) ∈ 𝓝 g₀ :=
      (H.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    have hev : ((Subtype.val : H → G) ∘ r) =ᶠ[𝓝 g₀] fun g : G ↦ (r g₀ : G) * (g₀⁻¹ * g) := by
      filter_upwards [hW_nhds] with g hg
      let h : H := ⟨g₀⁻¹ * g, hg⟩
      have hg_eq : g = g₀ * (h : G) := by simp [h]
      change (r g : G) = (r g₀ : G) * (g₀⁻¹ * g)
      conv_lhs => rw [hg_eq, map_mul, hr_coe h]
      rfl
    have hcont_rhs : ContinuousAt (fun g : G ↦ (r g₀ : G) * (g₀⁻¹ * g)) g₀ :=
      (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt
    exact hcont_rhs.congr hev.symm
  let sRaw : G → G := fun g ↦ g * ((r g : H) : G)⁻¹
  have hsRaw_wd : ∀ g₁ g₂ : G,
      (QuotientGroup.mk g₁ : G ⧸ H.toSubgroup) = QuotientGroup.mk g₂ → sRaw g₁ = sRaw g₂ := by
    intro g₁ g₂ hq
    let h : H := ⟨g₁⁻¹ * g₂, QuotientGroup.eq.mp hq⟩
    have hg₂ : g₂ = g₁ * (h : G) := by simp [h]
    dsimp only [sRaw]
    rw [hg₂, map_mul, hr_coe h]
    change g₁ * ((r g₁ : G))⁻¹ = (g₁ * (h : G)) * ((r g₁ : G) * (h : G))⁻¹
    rw [mul_inv, mul_comm ((r g₁ : G)⁻¹) ((h : G)⁻¹), ← mul_assoc,
      mul_assoc g₁ (h : G) (h : G)⁻¹, mul_inv_cancel, mul_one]
  let s : G ⧸ H.toSubgroup →* G :=
    { toFun := Quotient.lift sRaw (fun g₁ g₂ hrel ↦ hsRaw_wd g₁ g₂ (Quotient.sound hrel))
      map_one' := by change sRaw 1 = 1; simp [sRaw]
      map_mul' q₁ q₂ := by
        induction q₁ using QuotientGroup.induction_on with | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with | H g₂ =>
        change sRaw (g₁ * g₂) = sRaw g₁ * sRaw g₂
        dsimp only [sRaw]
        rw [map_mul]
        change (g₁ * g₂) * ((r g₁ : G) * (r g₂ : G))⁻¹ =
          (g₁ * ((r g₁ : G))⁻¹) * (g₂ * ((r g₂ : G))⁻¹)
        rw [mul_inv, mul_assoc, mul_left_comm g₂ ((r g₁ : G)⁻¹) ((r g₂ : G)⁻¹), ← mul_assoc] }
  have _ : DiscreteTopology (G ⧸ H.toSubgroup) := QuotientGroup.discreteTopology H.isOpen
  have hs_cont : Continuous s := continuous_of_discreteTopology
  refine ⟨{
    toFun g := (r g, QuotientGroup.mk g)
    invFun p := (p.1 : G) * s p.2
    left_inv g := by
      change (r g : G) * (g * ((r g : G))⁻¹) = g
      rw [mul_comm (r g : G), mul_assoc, inv_mul_cancel, mul_one]
    right_inv := by
      rintro ⟨h, q⟩
      induction q using QuotientGroup.induction_on with | H g =>
      have hs_mk : s (QuotientGroup.mk g) = g * ((r g : H) : G)⁻¹ := rfl
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [hs_mk, map_mul, hr_coe h, map_mul, map_inv, hr_coe (r g), mul_inv_cancel, mul_one]
      · dsimp only
        rw [hs_mk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, one_mul,
          QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          (QuotientGroup.eq_one_iff ((r g : H) : G)).mpr (r g).2, inv_one, mul_one]
    map_mul' g₁ g₂ := Prod.ext (map_mul r g₁ g₂) rfl
    continuous_toFun := hr_cont.prodMk QuotientGroup.continuous_mk
    continuous_invFun :=
      (continuous_subtype_val.comp continuous_fst).mul (hs_cont.comp continuous_snd)
  }⟩

private lemma locallyConnectedSpace_of_isOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyConnectedSpace X] {f : X → Y} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    LocallyConnectedSpace Y :=
  (hf_open.isQuotientMap hf_cont hf_surj).locallyConnectedSpace

private lemma discreteTopology_of_locallyConnectedSpace_of_totallyDisconnectedSpace
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [TotallyDisconnectedSpace X] :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [← totallyDisconnectedSpace_iff_connectedComponent_singleton.mp ‹_› x]
  exact isOpen_connectedComponent

end DualityAndSplitting

/-! ### Section 2: Connected Locally Euclidean Hausdorff LCA Groups -/

section ConnectedStructure

private def intPiToRatPi {r r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin r' → ℚ) where
  toFun v k := ∑ j : Fin r, v j * (φ (Pi.single j 1) k : ℚ)
  map_add' u v := funext fun k ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := funext fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private lemma intPiToRatPi_apply_int {r r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (z : Fin r → ℤ) (k : Fin r') :
    intPiToRatPi φ (fun j ↦ (z j : ℚ)) k = (φ z k : ℚ) := by
  have hz_sum : z = ∑ j : Fin r, z j • Pi.single j (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hφ_sum : φ z = ∑ j : Fin r, z j • φ (Pi.single j 1) := by
    conv_lhs => rw [hz_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_zsmul φ (z j) (Pi.single j 1)
  rw [hφ_sum, Finset.sum_apply, Int.cast_sum]
  dsimp only [intPiToRatPi, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
  rfl

private lemma finrank_le_of_injective_int_pi {r r' : ℕ}
    (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hφ : Function.Injective φ) :
    r ≤ r' := by
  let ψ := intPiToRatPi φ
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let N : ℕ := ∏ j : Fin r, (v j).den
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (v j).pos).ne'
    let z : Fin r → ℤ := fun j ↦ (v j).num * ((N / (v j).den : ℕ) : ℤ)
    have hz_cast : ∀ j : Fin r, (z j : ℚ) = (N : ℚ) * v j := fun j ↦ by
      dsimp only [z]
      have hd_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).pos.ne'
      have hmul_div : ((N / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den (v j)]
      rw [← hmul_div]; field_simp [hd_ne]
    have hφz : φ z = 0 := by
      ext k
      have hk : (φ z k : ℚ) = (N : ℚ) * ψ v k := by
        rw [← intPiToRatPi_apply_int φ z k]
        simp only [ψ, intPiToRatPi, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_cast j, mul_assoc]
      exact Int.cast_eq_zero.mp (by rw [hk, congrFun hv k, Pi.zero_apply, mul_zero])
    have hz0 : z = 0 := hφ (hφz.trans (map_zero φ).symm)
    ext j
    exact (mul_eq_zero.mp
      (by rw [← hz_cast j, hz0, Pi.zero_apply, Int.cast_zero] :
        (N : ℚ) * v j = 0)).resolve_left hN_ne
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hψ_inj

private lemma finrank_ge_of_finite_quotient_int_pi {r r' : ℕ}
    (φ : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (hfin : Finite ((Fin r' → ℤ) ⧸ φ.range)) :
    r' ≤ r := by
  let ψ := intPiToRatPi φ
  have hgen : ∀ k : Fin r', ∃ v : Fin r → ℚ, ψ v = Pi.single k 1 := by
    intro k
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ QuotientAddGroup.mk (s := φ.range)
        (n • Pi.single (M := fun _ ↦ ℤ) k (1 : ℤ)))
    have hex : ∃ (m : ℕ) (z : Fin r → ℤ),
        0 < m ∧ φ z = m • Pi.single (M := fun _ ↦ ℤ) k (1 : ℤ) := by
      have hdiff : ∀ a b : ℕ, a < b →
          QuotientAddGroup.mk (s := φ.range) (b • Pi.single k (1 : ℤ)) =
            QuotientAddGroup.mk (a • Pi.single k (1 : ℤ)) →
          ∃ z : Fin r → ℤ, φ z = (b - a) • Pi.single k (1 : ℤ) := by
        intro a b hab hq
        obtain ⟨z, hz⟩ : (b • Pi.single k (1 : ℤ)) - (a • Pi.single k (1 : ℤ)) ∈ φ.range := by
          rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]; exact hq
        refine ⟨z, hz.trans ?_⟩
        have hnat : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Nat.cast_sub hab.le
        conv_rhs => rw [← natCast_zsmul, hnat, sub_smul, natCast_zsmul, natCast_zsmul]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨z, hz⟩ := hdiff n₁ n₂ hlt heq.symm
        exact ⟨n₂ - n₁, z, Nat.sub_pos_of_lt hlt, hz⟩
      · obtain ⟨z, hz⟩ := hdiff n₂ n₁ hgt heq
        exact ⟨n₁ - n₂, z, Nat.sub_pos_of_lt hgt, hz⟩
    obtain ⟨m, z, hm_pos, hz⟩ := hex
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    refine ⟨fun j ↦ (z j : ℚ) / (m : ℚ), funext fun k' ↦ ?_⟩
    have hfactor : ψ (fun j ↦ (z j : ℚ) / (m : ℚ)) k' = (m : ℚ)⁻¹ * (φ z k' : ℚ) := by
      rw [← intPiToRatPi_apply_int φ z k']
      simp only [ψ, intPiToRatPi, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hz]
    by_cases hk' : k' = k
    · subst hk'; simp [hm_ne]
    · simp [Pi.single_eq_of_ne hk']
  choose vk hvk using hgen
  have hrange : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw_sum : w = ∑ k : Fin r', w k • Pi.single k (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_sum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (w k) ⟨vk k, hvk k⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hdim
  omega

private lemma addEquiv_pi_int_of_injective_of_finite_quotient {A : Type u} [AddCommGroup A]
    (htf : ∀ (k : ℕ) (a : A), k ≠ 0 → k • a = 0 → a = 0)
    {r : ℕ} (ι : (Fin r → ℤ) →+ A) (hι : Function.Injective ι)
    (hfin : Finite (A ⧸ ι.range)) :
    Nonempty (A ≃+ (Fin r → ℤ)) := by
  classical
  have _ : Fintype (A ⧸ ι.range) := Fintype.ofFinite _
  have hfg : AddGroup.FG A := by
    let S₁ : Finset A := Finset.univ.image fun j : Fin r ↦ ι (Pi.single j 1)
    let S₂ : Finset A := Finset.univ.image fun q : A ⧸ ι.range ↦ Quotient.out q
    refine AddGroup.fg_iff.mpr
      ⟨(S₁ : Set A) ∪ (S₂ : Set A), eq_top_iff.mpr ?_, S₁.finite_toSet.union S₂.finite_toSet⟩
    intro a _
    let q : A ⧸ ι.range := QuotientAddGroup.mk a
    obtain ⟨z, hz⟩ : a - Quotient.out q ∈ ι.range := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]; simp [q]
    have hz_sum : z = ∑ j : Fin r, z j • Pi.single j (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hιz : ι z ∈ AddSubgroup.closure ((S₁ : Set A) ∪ (S₂ : Set A)) := by
      rw [hz_sum, map_sum]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_union_left _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))) _
    have hout : Quotient.out q ∈ AddSubgroup.closure ((S₁ : Set A) ∪ (S₂ : Set A)) :=
      AddSubgroup.subset_closure (Set.mem_union_right _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
    rw [eq_add_of_sub_eq' hz.symm]
    exact AddSubgroup.add_mem _ hout hιz
  obtain ⟨r', l, d, ⟨eA⟩⟩ := SchwartzBruhat.exists_addEquiv_discreteFactor (D := A)
  have hl_empty : IsEmpty (Fin l) := by
    refine ⟨fun i ↦ ?_⟩
    let z : ∀ j : Fin l, ZMod (d j + 2) := Pi.single i 1
    have hord : (d i + 2) • ((0 : Fin r' → ℤ), z) = 0 := by
      refine Prod.ext (by simp) (funext fun j ↦ ?_)
      change (d i + 2) • (Pi.single i (1 : ZMod (d i + 2)) : ∀ k : Fin l, ZMod (d k + 2)) j = 0
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      · simp [Pi.single_eq_of_ne hji]
    have hordA : (d i + 2) • eA.symm (0, z) = 0 := by
      apply eA.injective; rw [map_nsmul, eA.apply_symm_apply, map_zero, hord]
    have h0z : ((0 : Fin r' → ℤ), z) = 0 := by
      simpa using congrArg eA (htf (d i + 2) _ (Nat.succ_ne_zero _) hordA)
    have h10 : (1 : ZMod (d i + 2)) = 0 := by
      have h := congrFun (congrArg Prod.snd h0z) i; simpa [z] using h
    have _ : Fact (1 < d i + 2) := ⟨by omega⟩
    have _ : Nontrivial (ZMod (d i + 2)) := inferInstance
    exact one_ne_zero h10
  let eA' : A ≃+ (Fin r' → ℤ) :=
    { toFun a := (eA a).1
      invFun x := eA.symm (x, 0)
      left_inv a := by
        have h2 : (eA a).2 = 0 := Subsingleton.elim _ _
        calc eA.symm ((eA a).1, 0) = eA.symm (eA a) := by rw [← h2]
          _ = a := eA.symm_apply_apply a
      right_inv x := by simp
      map_add' a b := by simp }
  let φ : (Fin r → ℤ) →+ (Fin r' → ℤ) := eA'.toAddMonoidHom.comp ι
  have hφ_fin : Finite ((Fin r' → ℤ) ⧸ φ.range) :=
    Finite.of_equiv _ (QuotientAddGroup.congr ι.range φ.range eA' (by
      ext x
      simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, φ, AddMonoidHom.comp_apply]
      exact ⟨fun ⟨a, ⟨z, hz⟩, ha⟩ ↦ ⟨z, ha ▸ hz ▸ rfl⟩, fun ⟨z, hz⟩ ↦ ⟨ι z, ⟨z, rfl⟩, hz⟩⟩
      )).toEquiv
  have hr_eq : r' = r :=
    le_antisymm (finrank_ge_of_finite_quotient_int_pi φ hφ_fin)
      (finrank_le_of_injective_int_pi φ (eA'.injective.comp hι))
  subst hr_eq
  exact ⟨eA'⟩

private lemma exists_dual_hom_of_injective_int_pi {r : ℕ} {D₀ : Type u} [CommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (ι : (Fin r → ℤ) →+ Additive D₀) (hι : Function.Injective ι) :
    ∃ σ : (Fin r → ℝ) → PontryaginDual D₀,
      Continuous σ ∧ σ 0 = 1 ∧ (∀ t₁ t₂, σ (t₁ + t₂) = σ t₁ * σ t₂) ∧
      (∀ (t : Fin r → ℝ) (j : Fin r),
        σ t (Additive.toMul (ι (Pi.single j 1))) = AddCircle.toCircle (t j : UnitAddCircle)) ∧
      Set.InjOn σ {t : Fin r → ℝ | ∀ j : Fin r, |t j| < 1 / 4} := by
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible (Fin r → ℝ)).extension_property_addMonoidHom
    ι hι
    { toFun z j := (z j : ℝ)
      map_zero' := by ext j; simp
      map_add' z₁ z₂ := by ext j; simp }
  let term (t : Fin r → ℝ) (d : D₀) (j : Fin r) : UnitAddCircle :=
    ((t j * F (Additive.ofMul d) j : ℝ) : UnitAddCircle)
  let σ : (Fin r → ℝ) → PontryaginDual D₀ := fun t ↦
    { toFun d := AddCircle.toCircle (∑ j : Fin r, term t d j)
      map_one' := by
        simp only [term, ofMul_one, map_zero, Pi.zero_apply, mul_zero, AddCircle.coe_zero,
          Finset.sum_const_zero]
        exact AddCircle.toCircle_zero
      map_mul' d₁ d₂ := by
        have hsum : (∑ j : Fin r, term t (d₁ * d₂) j) =
            (∑ j : Fin r, term t d₁ j) + (∑ j : Fin r, term t d₂ j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [term, ofMul_mul, map_add, Pi.add_apply, mul_add, AddCircle.coe_add]
        rw [hsum, AddCircle.toCircle_add]
      continuous_toFun := continuous_of_discreteTopology }
  have hσ_cont : Continuous σ := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry σ ?_
    rw [continuous_prod_of_discrete_right]
    intro d
    refine AddCircle.continuous_toCircle.comp ?_
    have hsum_cont : ∀ s : Finset (Fin r),
        Continuous fun t : Fin r → ℝ ↦ ∑ j ∈ s, term t d j := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_apply j).mul continuous_const)).add ih
    exact hsum_cont Finset.univ
  have hσ_zero : σ 0 = 1 := PontryaginDual.ext fun d ↦ by
    change AddCircle.toCircle (∑ j : Fin r, term 0 d j) = 1
    simp [term, AddCircle.toCircle_zero]
  have hσ_add : ∀ t₁ t₂ : Fin r → ℝ, σ (t₁ + t₂) = σ t₁ * σ t₂ := fun t₁ t₂ ↦
    PontryaginDual.ext fun d ↦ by
      have hsum : (∑ j : Fin r, term (t₁ + t₂) d j) =
          (∑ j : Fin r, term t₁ d j) + (∑ j : Fin r, term t₂ d j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [term, Pi.add_apply, add_mul, AddCircle.coe_add]
      change AddCircle.toCircle _ = AddCircle.toCircle _ * AddCircle.toCircle _
      rw [hsum, AddCircle.toCircle_add]
  have hσ_dj : ∀ (t : Fin r → ℝ) (j : Fin r),
      σ t (Additive.toMul (ι (Pi.single j 1))) = AddCircle.toCircle (t j : UnitAddCircle) := by
    intro t j
    let dj : D₀ := Additive.toMul (ι (Pi.single j 1))
    have hFj : ∀ k : Fin r,
        F (Additive.ofMul dj) k = (((Pi.single j (1 : ℤ) : Fin r → ℤ) k : ℤ) : ℝ) := fun k ↦ by
      change F (ι (Pi.single j 1)) k = _
      exact congrFun (DFunLike.congr_fun hF (Pi.single j 1)) k
    change AddCircle.toCircle (∑ k : Fin r, term t dj k) = _
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [term, hFj j, Pi.single_eq_same, Int.cast_one, mul_one]
    · intro k _ hkj
      simp only [term, hFj k, Pi.single_eq_of_ne hkj, Int.cast_zero, mul_zero, AddCircle.coe_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hσ_inj : Set.InjOn σ {t : Fin r → ℝ | ∀ j : Fin r, |t j| < 1 / 4} := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext k
    have hcircle :
        AddCircle.toCircle (t₁ k : UnitAddCircle) = AddCircle.toCircle (t₂ k : UnitAddCircle) := by
      rw [← hσ_dj t₁ k, ← hσ_dj t₂ k, heq]
    rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0),
      ← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0)] at hcircle
    have huc := (AddCircle.homeomorphCircle one_ne_zero).injective hcircle
    let c := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2)
    have hsrc : ∀ t : Fin r → ℝ, (∀ j : Fin r, |t j| < 1 / 4) → t k ∈ c.source := fun t ht ↦ by
      simp only [c, AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
      constructor <;> linarith [abs_lt.mp (ht k)]
    exact c.injOn (hsrc t₁ ht₁) (hsrc t₂ ht₂) huc
  exact ⟨σ, hσ_cont, hσ_zero, hσ_add, hσ_dj, hσ_inj⟩

private lemma dim_le_of_injective_int_pi {d m r : ℕ} {C : Type u} [CommGroup C]
    [TopologicalSpace C] (hEuc : IsLocallyEuclideanOfDim d C)
    {D₀ : Type u} [CommGroup D₀] [TopologicalSpace D₀] [DiscreteTopology D₀]
    (eC : C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) × PontryaginDual D₀)
    (ι : (Fin r → ℤ) →+ Additive D₀) (hι : Function.Injective ι) :
    m + r ≤ d := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ_cont, hσ_zero, _, _, hσ_inj⟩ := exists_dual_hom_of_injective_int_pi ι hι
  let eLp_m := EuclideanSpace.equiv (Fin m) ℝ
  let eLp_d := EuclideanSpace.equiv (Fin d) ℝ
  let eLp_mr := EuclideanSpace.equiv (Fin (m + r)) ℝ
  let Φ : EuclideanSpace ℝ (Fin (m + r)) → C := fun w ↦
    eC.symm (Multiplicative.ofAdd (eLp_m.symm fun i : Fin m ↦ w (Fin.castAdd r i)),
      σ fun j : Fin r ↦ w (Fin.natAdd m j))
  have hΦ_cont : Continuous Φ := eC.symm.continuous.comp (Continuous.prodMk
    (continuous_ofAdd.comp (eLp_m.symm.continuous.comp
      (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd r i)).comp eLp_mr.continuous)))
    (hσ_cont.comp (continuous_pi fun j ↦
      (continuous_apply (Fin.natAdd m j)).comp eLp_mr.continuous)))
  have hΦ_zero : Φ 0 = 1 := by
    have h1 : (eLp_m.symm fun _ : Fin m ↦ (0 : ℝ)) = 0 := map_zero eLp_m.symm
    change eC.symm (Multiplicative.ofAdd (eLp_m.symm fun _ : Fin m ↦ (0 : ℝ)), σ 0) = 1
    rw [h1, hσ_zero, ofAdd_zero]; exact map_one eC.symm
  let U₀ : Set (EuclideanSpace ℝ (Fin (m + r))) :=
    {w | ∀ j : Fin r, |w (Fin.natAdd m j)| < 1 / 4}
  have hU₀_open : IsOpen U₀ := by
    have heq : U₀ = ⋂ j : Fin r,
        (fun w : EuclideanSpace ℝ (Fin (m + r)) ↦ w (Fin.natAdd m j)) ⁻¹'
          Set.Ioo (-1 / 4) (1 / 4) := by
      ext w
      simp only [U₀, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, abs_lt]
      exact forall_congr' fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage ((continuous_apply (Fin.natAdd m j)).comp eLp_mr.continuous)
  have hU₀_inj : Set.InjOn Φ U₀ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hpair := eC.symm.injective heq
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hfst : (eLp_m.symm fun l : Fin m ↦ w₁ (Fin.castAdd r l)) =
          (eLp_m.symm fun l : Fin m ↦ w₂ (Fin.castAdd r l)) :=
        Multiplicative.ofAdd.injective (congrArg Prod.fst hpair)
      have h1 := congrFun (congrArg eLp_m hfst) i
      rw [eLp_m.apply_symm_apply, eLp_m.apply_symm_apply] at h1
      exact h1
    · exact congrFun (hσ_inj hw₁ hw₂ (congrArg Prod.snd hpair)) j
  obtain ⟨UC, VC, hUC_open, h1UC, _, ⟨ψ⟩⟩ := hEuc (1 : C)
  let U₁ : Set (EuclideanSpace ℝ (Fin (m + r))) := U₀ ∩ Φ ⁻¹' UC
  have h0U₁ : (0 : EuclideanSpace ℝ (Fin (m + r))) ∈ U₁ :=
    ⟨fun j ↦ by simp, by rw [Set.mem_preimage, hΦ_zero]; exact h1UC⟩
  let pad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + r)) := fun y ↦
    eLp_mr.symm fun k : Fin (m + r) ↦ if hk : k.1 < d then eLp_d y ⟨k.1, hk⟩ else 0
  have hpad_cont : Continuous pad :=
    eLp_mr.symm.continuous.comp (continuous_pi fun k ↦ by
      by_cases hk : k.1 < d
      · have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
            if hk' : k.1 < d then eLp_d y ⟨k.1, hk'⟩ else 0) = fun y ↦ eLp_d y ⟨k.1, hk⟩ :=
          funext fun y ↦ by split_ifs; rfl
        rw [hfun]; exact (continuous_apply ⟨k.1, hk⟩).comp eLp_d.continuous
      · have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
            if hk' : k.1 < d then eLp_d y ⟨k.1, hk'⟩ else 0) = fun _ ↦ 0 :=
          funext fun y ↦ by split_ifs; rfl
        rw [hfun]; exact continuous_const)
  have hpad_inj : Function.Injective pad := by
    intro y₁ y₂ hy
    apply eLp_d.injective; ext ⟨i, hi⟩
    have h1 := congrFun (congrArg eLp_mr hy) ⟨i, hi.trans hlt⟩
    dsimp only [pad] at h1
    rw [eLp_mr.apply_symm_apply, eLp_mr.apply_symm_apply] at h1
    dsimp only at h1; split_ifs at h1; exact h1
  have hpad_coord : ∀ y : EuclideanSpace ℝ (Fin d), pad y ⟨d, hlt⟩ = 0 := fun y ↦ by
    change (eLp_mr (pad y)) ⟨d, hlt⟩ = 0
    dsimp only [pad]; rw [eLp_mr.apply_symm_apply]; dsimp only
    split_ifs with h
    · exact absurd h (lt_irrefl d)
    · rfl
  let g : EuclideanSpace ℝ (Fin (m + r)) → EuclideanSpace ℝ (Fin (m + r)) := fun w ↦
    if hw : Φ w ∈ UC then pad (ψ ⟨Φ w, hw⟩) else 0
  have hg_eq : ∀ w (hw : Φ w ∈ UC), g w = pad (ψ ⟨Φ w, hw⟩) := fun w hw ↦ by
    dsimp only [g]; split_ifs; rfl
  have hg_cont : ContinuousOn g U₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hpad_cont.comp (continuous_subtype_val.comp (ψ.continuous.comp
      ((hΦ_cont.comp continuous_subtype_val).subtype_mk _)))).congr fun w ↦
        (hg_eq w.1 w.2.2).symm
  have hg_inj : Set.InjOn g U₁ := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hg_eq w₁ hw₁.2, hg_eq w₂ hw₂.2] at heq
    exact hU₀_inj hw₁.1 hw₂.1 (congrArg Subtype.val (ψ.injective (Subtype.ext (hpad_inj heq))))
  have himg_open : IsOpen (g '' U₁) := by
    have _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + r))) (EuclideanSpace ℝ (Fin (m + r))) :=
      chartedSpaceSelf _
    exact (hU₀_open.inter (hUC_open.preimage hΦ_cont)).image_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin (m + r))) (F := EuclideanSpace ℝ (Fin (m + r)))
      hg_cont hg_inj rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp himg_open (g 0) ⟨0, h0U₁, rfl⟩
  let ed : EuclideanSpace ℝ (Fin (m + r)) := eLp_mr.symm (Pi.single ⟨d, hlt⟩ 1)
  have hed_coord : ed ⟨d, hlt⟩ = 1 := by
    change (eLp_mr ed) ⟨d, hlt⟩ = 1; dsimp only [ed]
    rw [eLp_mr.apply_symm_apply, Pi.single_eq_same]
  have hed_norm : ‖ed‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin (m + r), ‖ed i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single_of_mem ⟨d, hlt⟩ (Finset.mem_univ _)]
      · simp [hed_coord]
      · intro i _ hid
        have hval : ed i = 0 := by
          change (eLp_mr ed) i = 0; dsimp only [ed]
          rw [eLp_mr.apply_symm_apply, Pi.single_eq_of_ne hid]
        simp [hval]
    rw [hsum, Real.sqrt_one]
  let y₁ : EuclideanSpace ℝ (Fin (m + r)) := g 0 + ((δ / 2 : ℝ) • ed)
  have hy₁_ball : y₁ ∈ Metric.ball (g 0) δ := by
    rw [Metric.mem_ball]
    have hdist : dist y₁ (g 0) = ‖(δ / 2 : ℝ) • ed‖ := by
      dsimp only [y₁]; rw [dist_eq_norm, add_sub_cancel_left]
    rw [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos), hed_norm, mul_one]
    exact half_lt_self hδ_pos
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := hδ_ball hy₁_ball
  have hy₁_coord : y₁ ⟨d, hlt⟩ = 0 := by
    rw [show y₁ = g w₁ from hw₁_eq.symm, hg_eq w₁ hw₁.2]
    exact hpad_coord _
  have hy₁_val : y₁ ⟨d, hlt⟩ = δ / 2 := by
    have hg0 : g 0 ⟨d, hlt⟩ = 0 := by rw [hg_eq 0 h0U₁.2]; exact hpad_coord _
    change g 0 ⟨d, hlt⟩ + (δ / 2) * ed ⟨d, hlt⟩ = δ / 2; rw [hg0, hed_coord]; ring
  linarith

private lemma finite_dualAnnihilator_of_maximal_free {m r : ℕ} {C : Type u} [CommGroup C]
    [TopologicalSpace C] (hEuc_lc : LocallyConnectedSpace C)
    {D₀ : Type u} [CommGroup D₀] [TopologicalSpace D₀] [DiscreteTopology D₀]
    (eC : C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) × PontryaginDual D₀)
    (ι : (Fin r → ℤ) →+ Additive D₀) (hι : Function.Injective ι)
    (htor : ∀ a : Additive D₀, ∃ k : ℕ, k ≠ 0 ∧ k • a ∈ ι.range) :
    Finite (PontryaginDual.dualAnnihilator (ι.range.toSubgroup : Subgroup D₀)) := by
  classical
  let H : Subgroup D₀ := ι.range.toSubgroup
  let KL : Subgroup (PontryaginDual D₀) := PontryaginDual.dualAnnihilator H
  have hKL_closed : IsClosed (KL : Set (PontryaginDual D₀)) :=
    PontryaginDual.isClosed_dualAnnihilator H
  let hKL_comp : IsCompact (KL : Set (PontryaginDual D₀)) :=
    isCompact_univ.of_isClosed_subset hKL_closed (Set.subset_univ _)
  have _ : CompactSpace KL := isCompact_iff_compactSpace.mp hKL_comp
  have _ : TotallyDisconnectedSpace KL := by
    refine ⟨fun S _ hS χ₁ hχ₁ χ₂ hχ₂ ↦ ?_⟩
    apply Subtype.ext; apply PontryaginDual.ext; intro d₀
    obtain ⟨k, hk_ne, hk_mem⟩ := htor (Additive.ofMul d₀)
    have hdk_H : d₀ ^ k ∈ H := by
      change Additive.ofMul (d₀ ^ k) ∈ ι.range
      rw [ofMul_pow]
      exact hk_mem
    let Roots : Set Circle := {z : Circle | z ^ k = 1}
    have hRoots_fin : Roots.Finite := by
      let Ppoly : Polynomial ℂ := Polynomial.X ^ k - 1
      have hP_ne : Ppoly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk_ne) 1
      refine (Ppoly.roots.toFinset.finite_toSet.preimage
        Subtype.val_injective.injOn).subset fun z hz ↦ ?_
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Ppoly]
      have h1 : ((z ^ k : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
        congrArg (fun w : Circle ↦ (w : ℂ)) hz
      simpa [sub_eq_zero] using h1
    have _ : Finite Roots := hRoots_fin.to_subtype
    have _ : DiscreteTopology Roots := Finite.instDiscreteTopology
    let ev : KL → Roots := fun χ ↦ ⟨χ.1 d₀, by
      change (χ.1 d₀) ^ k = 1; rw [← map_pow]
      exact (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) (d₀ ^ k) hdk_H⟩
    have hev_cont : Continuous ev :=
      ((continuous_eval_const (F := D₀ →ₜ* Circle) d₀).comp
        continuous_subtype_val).subtype_mk _
    exact congrArg Subtype.val
      (IsPreconnected.subsingleton
        (hS.image ev hev_cont.continuousOn) ⟨χ₁, hχ₁, rfl⟩ ⟨χ₂, hχ₂, rfl⟩)
  obtain ⟨σ, hσ_cont, _, _, hσ_dj, _⟩ := exists_dual_hom_of_injective_int_pi ι hι
  let dj : Fin r → D₀ := fun j ↦ Additive.toMul (ι (Pi.single j 1))
  have hdj_H : ∀ j : Fin r, dj j ∈ H := fun j ↦ ⟨Pi.single j 1, rfl⟩
  let c := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2)
  let eCircle := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have heCircle_neg_half : eCircle ((-1 / 2 : ℝ) : UnitAddCircle) = -1 := by
    have hhalf : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨1, ?_⟩; simp only [zsmul_eq_mul, mul_one]; norm_num
    rw [AddCircle.homeomorphCircle_apply, hhalf, AddCircle.toCircle_half_period one_ne_zero]
  have hz_tgt_iff : ∀ z : Circle, eCircle.symm z ∈ c.target ↔ z ≠ -1 := fun z ↦ by
    change eCircle.symm z ∈ ({((-1 / 2 : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle) ↔ z ≠ -1
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, not_iff_not]
    exact ⟨fun h ↦ by rw [← heCircle_neg_half, ← h, eCircle.apply_symm_apply],
      fun h ↦ by rw [h, ← heCircle_neg_half, eCircle.symm_apply_apply]⟩
  let B : Set (Fin r → ℝ) := {t | ∀ j : Fin r, t j ∈ c.source}
  have h0B : (0 : Fin r → ℝ) ∈ B := fun j ↦ by
    simp only [Pi.zero_apply, c, AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
    constructor <;> norm_num
  let UW : Set (PontryaginDual D₀) := {χ | ∀ j : Fin r, χ (dj j) ≠ -1}
  have hUW_open : IsOpen UW := by
    have heq : UW = ⋂ j : Fin r, (fun χ : PontryaginDual D₀ ↦ χ (dj j)) ⁻¹' ({-1}ᶜ) := by
      ext χ; simp [UW]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_compl_singleton.preimage (continuous_eval_const (F := D₀ →ₜ* Circle) (dj j))
  let τ : {χ // χ ∈ UW} → {t // t ∈ B} := fun χ ↦
    ⟨fun j ↦ c.symm (eCircle.symm (χ.1 (dj j))),
      fun j ↦ c.map_target ((hz_tgt_iff (χ.1 (dj j))).mpr (χ.2 j))⟩
  have hτ_cont : Continuous τ :=
    Continuous.subtype_mk (continuous_pi fun j ↦
      ContinuousOn.comp_continuous c.continuousOn_invFun
        (eCircle.symm.continuous.comp
          ((continuous_eval_const (F := D₀ →ₜ* Circle) (dj j)).comp continuous_subtype_val))
        (fun χ ↦ (hz_tgt_iff (χ.1 (dj j))).mpr (by exact χ.2 j))) _
  have hκ_mem : ∀ χ : {χ // χ ∈ UW}, χ.1 * (σ (τ χ).1)⁻¹ ∈ KL := by
    intro χ; rw [PontryaginDual.mem_dualAnnihilator_iff]; intro x hx
    obtain ⟨z, hz⟩ := hx
    have hx_eq : x = Additive.toMul (ι z) := congrArg Additive.toMul hz.symm
    have hz_sum : z = ∑ j : Fin r, z j • Pi.single j (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hx_prod : x = ∏ j : Fin r, (dj j) ^ (z j) := by
      have hprod_add : ∀ s : Finset (Fin r),
          Additive.toMul (∑ j ∈ s, z j • ι (Pi.single j 1)) = ∏ j ∈ s, (dj j) ^ (z j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj, toMul_add, ih, ← toMul_zsmul]
      have hmap : ι z = ∑ j : Fin r, z j • ι (Pi.single j 1) := by
        conv_lhs => rw [hz_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_zsmul ι (z j) (Pi.single j 1)
      rw [hx_eq, hmap]
      exact hprod_add Finset.univ
    have hagree : ∀ j : Fin r, σ (τ χ).1 (dj j) = χ.1 (dj j) := fun j ↦ by
      rw [hσ_dj, ← AddCircle.homeomorphCircle_apply]
      change eCircle (c (c.symm (eCircle.symm (χ.1 (dj j))))) = χ.1 (dj j)
      rw [c.right_inv ((hz_tgt_iff (χ.1 (dj j))).mpr (χ.2 j)), eCircle.apply_symm_apply]
    have heq_x : σ (τ χ).1 x = χ.1 x := by
      rw [hx_prod, map_prod, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [map_zpow, map_zpow, hagree j]
    simp [heq_x]
  let Ψ_to : {t // t ∈ B} × KL → {χ // χ ∈ UW} := fun p ↦ ⟨σ p.1.1 * p.2.1, fun j ↦ by
    rw [PontryaginDual.mul_apply,
      (PontryaginDual.mem_dualAnnihilator_iff.mp p.2.2) (dj j) (hdj_H j), mul_one, hσ_dj,
      ← hz_tgt_iff, ← AddCircle.homeomorphCircle_apply]
    change eCircle.symm (eCircle (c (p.1.1 j))) ∈ c.target
    rw [eCircle.symm_apply_apply]
    exact c.map_source (p.1.2 j)⟩
  let Ψ : {t // t ∈ B} × KL ≃ₜ {χ // χ ∈ UW} :=
    { toFun := Ψ_to
      invFun χ := (τ χ, ⟨χ.1 * (σ (τ χ).1)⁻¹, hκ_mem χ⟩)
      left_inv := by
        rintro ⟨t, κ⟩
        have hτ_eq : τ (Ψ_to (t, κ)) = t := by
          apply Subtype.ext; ext j
          change c.symm (eCircle.symm ((σ t.1 * κ.1) (dj j))) = t.1 j
          rw [PontryaginDual.mul_apply,
            (PontryaginDual.mem_dualAnnihilator_iff.mp κ.2) (dj j) (hdj_H j), mul_one, hσ_dj,
            ← AddCircle.homeomorphCircle_apply]
          change c.symm (eCircle.symm (eCircle (c (t.1 j)))) = t.1 j
          rw [eCircle.symm_apply_apply]; exact c.left_inv (t.2 j)
        refine Prod.ext hτ_eq (Subtype.ext ?_)
        change (σ t.1 * κ.1) * (σ (τ (Ψ_to (t, κ))).1)⁻¹ = κ.1
        rw [hτ_eq, mul_comm (σ t.1) κ.1, mul_assoc, mul_inv_cancel, mul_one]
      right_inv χ := by
        apply Subtype.ext
        change σ (τ χ).1 * (χ.1 * (σ (τ χ).1)⁻¹) = χ.1
        rw [mul_comm (χ.1) _, ← mul_assoc, mul_inv_cancel, one_mul]
      continuous_toFun :=
        (((hσ_cont.comp continuous_subtype_val).comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := hτ_cont.prodMk <|
        ((continuous_subtype_val.comp continuous_id).mul
          ((hσ_cont.comp (continuous_subtype_val.comp hτ_cont)).inv)).subtype_mk _ }
  have _ : LocallyConnectedSpace C := hEuc_lc
  have hlc_prod :
      LocallyConnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin m)) × PontryaginDual D₀) :=
    @Homeomorph.locallyConnectedSpace _ _ _ _ hEuc_lc eC.symm.toHomeomorph
  have hlc_dual : LocallyConnectedSpace (PontryaginDual D₀) :=
    @locallyConnectedSpace_of_isOpenMap_surjective _ _ _ _ hlc_prod Prod.snd
      continuous_snd isOpenMap_snd Prod.snd_surjective
  have hlc_uw : LocallyConnectedSpace {χ // χ ∈ UW} :=
    @IsOpen.locallyConnectedSpace _ _ hlc_dual UW hUW_open
  have hlc_prodB : LocallyConnectedSpace ({t // t ∈ B} × KL) :=
    @Homeomorph.locallyConnectedSpace _ _ _ _ hlc_uw Ψ
  have hlc_kl : LocallyConnectedSpace KL :=
    @locallyConnectedSpace_of_isOpenMap_surjective _ _ _ _ hlc_prodB Prod.snd
      continuous_snd isOpenMap_snd (fun κ ↦ ⟨(⟨0, h0B⟩, κ), rfl⟩)
  have hKL_disc : DiscreteTopology KL :=
    @discreteTopology_of_locallyConnectedSpace_of_totallyDisconnectedSpace KL _ hlc_kl ‹_›
  have hKL_fin : CompactSpace KL := isCompact_iff_compactSpace.mp hKL_comp
  exact @finite_of_compact_of_discrete KL _ hKL_fin hKL_disc

private lemma exists_connected_euclidean_prod_torus_of_dim {d : ℕ} {C : Type u} [CommGroup C]
    [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
    [ConnectedSpace C] (hEuc : IsLocallyEuclideanOfDim d C) :
    ∃ (m n : ℕ), Nonempty
      (C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
        Multiplicative (UnitAddTorus (Fin n))) := by
  classical
  -- Step 1: Compact subgroup `K ≤ C` with connected elementary abelian quotient `ℝ^m × 𝕋^{n₀}`.
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : C)
  obtain ⟨K, sig, hK_comp, _, ⟨eQK⟩⟩ :=
    SchwartzBruhat.exists_compact_ker_continuousMulEquiv_elementaryAbelianGroup
      ⟨K₀, hK₀_comp, Subgroup.closure_eq_top_of_mem_nhds_one hK₀_nhds⟩ Filter.univ_mem
  have _ : ConnectedSpace (C ⧸ K) :=
    connectedSpace_iff_univ.mpr ((QuotientGroup.mk_surjective (s := K)).range_eq ▸
      isConnected_range QuotientGroup.continuous_mk)
  have _ : ConnectedSpace (Multiplicative (SchwartzBruhat.ElementaryAbelianGroup sig)) :=
    connectedSpace_iff_univ.mpr (eQK.surjective.range_eq ▸ isConnected_range eQK.continuous)
  have _ : ConnectedSpace (SchwartzBruhat.DiscreteFactor sig) := by
    rw [connectedSpace_iff_univ]
    have hsurj : Function.Surjective
        (fun a : Multiplicative (SchwartzBruhat.ElementaryAbelianGroup sig) ↦
          (Multiplicative.toAdd a).2.2) :=
      fun d ↦ ⟨Multiplicative.ofAdd (0, 0, d), rfl⟩
    rw [← hsurj.range_eq]
    exact isConnected_range ((continuous_snd.comp continuous_snd).comp continuous_toAdd)
  have _ : Subsingleton (SchwartzBruhat.DiscreteFactor sig) := ⟨fun x y ↦ by
    have huniv : ({x} : Set (SchwartzBruhat.DiscreteFactor sig)) = Set.univ :=
      (isClopen_discrete {x}).eq_univ ⟨x, rfl⟩
    exact (huniv.symm ▸ Set.mem_univ y : y ∈ ({x} : Set _)).symm⟩
  let m : ℕ := sig.realDim
  let n₀ : ℕ := sig.torusDim
  let eElem : Multiplicative (SchwartzBruhat.ElementaryAbelianGroup sig) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n₀)) :=
    { toFun a := (Multiplicative.ofAdd (Multiplicative.toAdd a).1,
        Multiplicative.ofAdd (Multiplicative.toAdd a).2.1)
      invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2, 0)
      left_inv a := Multiplicative.toAdd.injective <|
        Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv _ := Prod.ext rfl rfl
      map_mul' _ _ := Prod.ext rfl rfl
      continuous_toFun :=
        (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
          (continuous_ofAdd.comp ((continuous_fst.comp continuous_snd).comp continuous_toAdd))
      continuous_invFun := continuous_ofAdd.comp
        ((continuous_toAdd.comp continuous_fst).prodMk
          ((continuous_toAdd.comp continuous_snd).prodMk continuous_const)) }
  -- Step 2: Dualize `C ⧸ K` to identify the open subgroup `dualAnnihilator K ≤ PontryaginDual C`.
  have hAnn_open : IsOpen (PontryaginDual.dualAnnihilator K : Set (PontryaginDual C)) :=
    (PontryaginDual.isCompact_iff_isOpen_dualAnnihilator hK_comp.isClosed).mp hK_comp
  let eAnn : PontryaginDual.dualAnnihilator K ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin m)) × (Fin n₀ → Multiplicative ℤ) :=
    ((PontryaginDual.dualAnnihilatorEquivQuotientDual hK_comp.isClosed).trans
      (PontryaginDual.congr (eQK.trans eElem))).trans
      ((PontryaginDual.prodMulEquiv _ _).trans
        (prodContinuousMulEquiv (SchwartzBruhat.pontryaginDualEuclideanSpaceEquiv m)
          (SchwartzBruhat.pontryaginDualUnitAddTorusEquiv n₀)))
  -- Step 3: Split off the open divisible `ℝ^m` factor from `PontryaginDual C`.
  let Vm_sub : Subgroup (PontryaginDual C) :=
    { carrier := {χ | ∃ h : PontryaginDual.dualAnnihilator K, h.1 = χ ∧ (eAnn h).2 = 1}
      mul_mem' := by
        rintro _ _ ⟨h₁, rfl, hh₁⟩ ⟨h₂, rfl, hh₂⟩
        exact ⟨h₁ * h₂, rfl, by rw [map_mul, Prod.snd_mul, hh₁, hh₂, mul_one]⟩
      one_mem' := ⟨1, rfl, by rw [map_one]; rfl⟩
      inv_mem' := by
        rintro _ ⟨h, rfl, hh⟩
        exact ⟨h⁻¹, rfl, by rw [map_inv, Prod.snd_inv, hh, inv_one]⟩ }
  have hVm_open : IsOpen (Vm_sub : Set (PontryaginDual C)) := by
    let S : Set (Multiplicative (EuclideanSpace ℝ (Fin m)) × (Fin n₀ → Multiplicative ℤ)) :=
      Set.univ ×ˢ ({1} : Set (Fin n₀ → Multiplicative ℤ))
    have himg : (Vm_sub : Set (PontryaginDual C)) =
        ((↑) : PontryaginDual.dualAnnihilator K → PontryaginDual C) '' (eAnn ⁻¹' S) := by
      ext χ
      simp only [SetLike.mem_coe, Vm_sub, Subgroup.mem_mk, Set.mem_image,
        Set.mem_preimage, S, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h, h2, h1⟩, fun ⟨h, h2, h1⟩ ↦ ⟨h, h1, h2⟩⟩
    rw [himg]
    exact hAnn_open.isOpenMap_subtype_val _
      ((isOpen_univ.prod (isOpen_discrete {1})).preimage eAnn.continuous)
  let Vm : OpenSubgroup (PontryaginDual C) := ⟨Vm_sub, hVm_open⟩
  let toAnn : Vm →* PontryaginDual.dualAnnihilator K :=
    { toFun v := ⟨v.1, by obtain ⟨h, hh, _⟩ := v.2; exact hh ▸ h.2⟩
      map_one' := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl }
  have htoAnn_cont : Continuous toAnn := continuous_induced_rng.mpr continuous_subtype_val
  let eVm : Vm ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) :=
    { toFun v := (eAnn (toAnn v)).1
      invFun u := ⟨(eAnn.symm (u, 1)).1, ⟨eAnn.symm (u, 1), rfl, by simp⟩⟩
      left_inv v := by
        apply Subtype.ext
        obtain ⟨h, hh, hh2⟩ := v.2
        have hv_eq : toAnn v = h := Subtype.ext hh.symm
        have hpair : eAnn h = ((eAnn h).1, 1) := Prod.ext rfl hh2
        change (eAnn.symm ((eAnn (toAnn v)).1, 1)).1 = v.1
        rw [hv_eq, ← hpair, eAnn.symm_apply_apply, hh]
      right_inv u := by
        have hsub : toAnn ⟨(eAnn.symm (u, 1)).1, ⟨eAnn.symm (u, 1), rfl, by simp⟩⟩ =
            eAnn.symm (u, 1) := Subtype.ext rfl
        change (eAnn (toAnn _)).1 = u
        rw [hsub, eAnn.apply_symm_apply]
      map_mul' v₁ v₂ := by
        rw [map_mul, map_mul, Prod.fst_mul]
      continuous_toFun := continuous_fst.comp (eAnn.continuous.comp htoAnn_cont)
      continuous_invFun :=
        (continuous_subtype_val.comp (eAnn.symm.continuous.comp
          (continuous_id.prodMk continuous_const))).subtype_mk _ }
  have hVm_div : ∀ v : Vm, ∀ k : ℕ, k ≠ 0 → ∃ y : Vm, y ^ k = v := by
    intro v k hk
    refine ⟨eVm.symm (Multiplicative.ofAdd ((k : ℝ)⁻¹ • Multiplicative.toAdd (eVm v))),
      eVm.injective ?_⟩
    rw [map_pow, eVm.apply_symm_apply, ← ofAdd_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk),
      one_smul, ofAdd_toAdd]
  obtain ⟨eSplit⟩ := exists_continuousMulEquiv_prod_quotient_of_openSubgroup_divisible Vm hVm_div
  let D₀ : Type u := PontryaginDual C ⧸ Vm.toSubgroup
  have _ : DiscreteTopology D₀ := QuotientGroup.discreteTopology Vm.isOpen
  let eDual : PontryaginDual C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) × D₀ :=
    eSplit.trans (prodContinuousMulEquiv eVm (ContinuousMulEquiv.refl D₀))
  have hD₀_tf : ∀ (k : ℕ) (a : Additive D₀), k ≠ 0 → k • a = 0 → a = 0 := by
    intro k a hk hka
    let x : D₀ := Additive.toMul a
    have hxk : x ^ k = 1 := by
      have h := congrArg Additive.toMul hka; simpa [x, toMul_nsmul] using h
    have hpow : (eDual.symm (1, x)) ^ k = (eDual.symm (1, 1)) ^ k := by
      rw [← map_pow, ← map_pow]; congr 1; exact Prod.ext rfl (hxk.trans (one_pow k).symm)
    have heq := (PontryaginDual.instHasUniqueRootsOfPreconnectedSpace C).pow_left_injective hk hpow
    exact Additive.toMul.injective (congrArg Prod.snd (eDual.symm.injective heq))
  -- Step 4: Dualize back via `PontryaginDual.bidualEquiv C`.
  let eC : C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) × PontryaginDual D₀ :=
    ((PontryaginDual.bidualEquiv C).trans (PontryaginDual.congr eDual)).trans
      ((PontryaginDual.prodMulEquiv _ _).trans
        (prodContinuousMulEquiv (SchwartzBruhat.pontryaginDualEuclideanSpaceEquiv m)
          (ContinuousMulEquiv.refl (PontryaginDual D₀))))
  -- Step 5 & 6: Pick a maximal free subgroup `ι : (Fin r → ℤ) →+ Additive D₀` with `m + r ≤ d`.
  let P : ℕ → Prop := fun r ↦ ∃ ι : (Fin r → ℤ) →+ Additive D₀, Function.Injective ι
  have hP0 : P 0 := ⟨0, fun x y _ ↦ Subsingleton.elim x y⟩
  have hP_le : ∀ r : ℕ, P r → r ≤ d := fun r ⟨ι, hι⟩ ↦ by
    have hmr := dim_le_of_injective_int_pi hEuc eC ι hι; omega
  let S : Finset ℕ := (Finset.range (d + 1)).filter P
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos d), hP0⟩
  let r : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨ι, hι⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hnot_succ : ¬ P (r + 1) := by
    intro hP1
    have hle := Finset.le_max' S (r + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_le (r + 1) hP1)), hP1⟩)
    omega
  have htor : ∀ a : Additive D₀, ∃ k : ℕ, k ≠ 0 ∧ k • a ∈ ι.range := by
    intro a; by_contra hall; push Not at hall
    have hint_zero : ∀ n : ℤ, n • a ∈ ι.range → n = 0 := by
      intro n hn; by_contra hn0
      have hnat_ne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
      rcases le_or_gt 0 n with hnonneg | hneg
      · exact hall n.natAbs hnat_ne (by rwa [← natCast_zsmul, Int.natAbs_of_nonneg hnonneg])
      · have hneg_eq : (n.natAbs : ℤ) = -n := by omega
        exact hall n.natAbs hnat_ne
          (by rw [← natCast_zsmul, hneg_eq, neg_smul]; exact ι.range.neg_mem hn)
    let ι' : (Fin (r + 1) → ℤ) →+ Additive D₀ :=
      { toFun v := ι (Fin.tail v) + v 0 • a
        map_zero' := by
          have htail0 : Fin.tail (0 : Fin (r + 1) → ℤ) = 0 := by ext j; rfl
          rw [htail0, map_zero, Pi.zero_apply, zero_zsmul, add_zero]
        map_add' u v := by
          have htail_add : Fin.tail (u + v) = Fin.tail u + Fin.tail v := by ext j; rfl
          rw [htail_add, map_add, Pi.add_apply, add_zsmul]; abel }
    refine hnot_succ ⟨ι', ?_⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : ι (Fin.tail v) + v 0 • a = 0 := hv
    have h0 : v 0 • a = ι (-Fin.tail v) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right hv'
    have hv0 : v 0 = 0 := hint_zero (v 0) ⟨-Fin.tail v, h0.symm⟩
    have htail0 : ι (Fin.tail v) = 0 := by
      rwa [hv0, zero_zsmul, add_zero] at hv'
    have htail : Fin.tail v = 0 := hι (htail0.trans (map_zero ι).symm)
    ext i
    rw [Pi.zero_apply]
    exact Fin.cases (by simpa using hv0) (fun j ↦ congrFun htail j) i
  -- Step 7 & 8: `KL := dualAnnihilator H` is finite, so `Additive D₀ ≃+ (Fin r → ℤ)`.
  have hKL_fin : Finite (PontryaginDual.dualAnnihilator (ι.range.toSubgroup : Subgroup D₀)) :=
    finite_dualAnnihilator_of_maximal_free hEuc.locallyConnectedSpace eC ι hι htor
  let H : Subgroup D₀ := ι.range.toSubgroup
  have _ : Finite (PontryaginDual.dualAnnihilator H) := hKL_fin
  have hH_closed : IsClosed (H : Set D₀) := isClosed_discrete _
  have hDualQuot_fin : Finite (PontryaginDual (D₀ ⧸ H)) :=
    Finite.of_equiv (PontryaginDual.dualAnnihilator H)
      (PontryaginDual.dualAnnihilatorEquivQuotientDual hH_closed).toEquiv
  have hDualQuot_disc : DiscreteTopology (PontryaginDual (D₀ ⧸ H)) := Finite.instDiscreteTopology
  have hQuot_disc : DiscreteTopology (D₀ ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have hQuot_comp : CompactSpace (D₀ ⧸ H) :=
    (PontryaginDual.compactSpace_iff_discreteTopology (D₀ ⧸ H)).mpr hDualQuot_disc
  have hQuot_fin : Finite (D₀ ⧸ H) :=
    @finite_of_compact_of_discrete (D₀ ⧸ H) _ hQuot_comp hQuot_disc
  have hAddQuot_fin : Finite (Additive D₀ ⧸ ι.range) :=
    @Finite.of_equiv _ _ hQuot_fin (Quotient.congr Additive.ofMul fun d₁ d₂ ↦ by
      change (QuotientGroup.leftRel H) d₁ d₂ ↔
        (QuotientAddGroup.leftRel ι.range) (Additive.ofMul d₁) (Additive.ofMul d₂)
      rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
      rfl)
  obtain ⟨eA⟩ := addEquiv_pi_int_of_injective_of_finite_quotient hD₀_tf ι hι hAddQuot_fin
  let eD₀ : D₀ ≃ₜ* (Fin r → Multiplicative ℤ) :=
    { toFun d j := Multiplicative.ofAdd (eA (Additive.ofMul d) j)
      invFun z := Additive.toMul (eA.symm fun j ↦ Multiplicative.toAdd (z j))
      left_inv d := by
        change Additive.toMul (eA.symm fun j ↦ eA (Additive.ofMul d) j) = d
        simp
      right_inv z := funext fun j ↦ by
        change Multiplicative.ofAdd (eA (eA.symm fun k ↦ Multiplicative.toAdd (z k)) j) = z j
        rw [eA.apply_symm_apply]
        rfl
      map_mul' d₁ d₂ := funext fun j ↦ by
        change Multiplicative.ofAdd (eA (Additive.ofMul d₁ + Additive.ofMul d₂) j) =
          Multiplicative.ofAdd (eA (Additive.ofMul d₁) j) *
            Multiplicative.ofAdd (eA (Additive.ofMul d₂) j)
        rw [map_add, Pi.add_apply, ofAdd_add]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let eTorus : PontryaginDual (Fin r → Multiplicative ℤ) ≃ₜ*
      Multiplicative (UnitAddTorus (Fin r)) :=
    (PontryaginDual.congr (SchwartzBruhat.pontryaginDualUnitAddTorusEquiv r).symm).trans
      (PontryaginDual.bidualEquiv (Multiplicative (UnitAddTorus (Fin r)))).symm
  exact ⟨m, r, ⟨eC.trans (prodContinuousMulEquiv (ContinuousMulEquiv.refl _)
    ((PontryaginDual.congr eD₀).trans eTorus))⟩⟩

end ConnectedStructure

/-! ### Section 3: Structure Theorem (Theorem D.1.4.2), Lie Structure, and NSS -/

namespace TopologicalGroup

open TopologicalSpace

/-- **Structure of connected locally Euclidean Hausdorff LCA groups**: every connected locally
Euclidean Hausdorff locally compact abelian group `C` is topologically isomorphic to
`Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n))` for some
`m n : ℕ`. -/
theorem IsLocallyEuclidean.exists_connected_euclidean_prod_torus {C : Type*} [CommGroup C]
    [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C] [T2Space C]
    [ConnectedSpace C] (hC : IsLocallyEuclidean C) :
    ∃ (m n : ℕ), Nonempty
      (C ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
        Multiplicative (UnitAddTorus (Fin n))) := by
  obtain ⟨d, hd⟩ := hC
  exact exists_connected_euclidean_prod_torus_of_dim hd

/-- **Component-quotient splitting of locally Euclidean Hausdorff LCA groups**: every locally
Euclidean Hausdorff locally compact abelian group `G` is topologically isomorphic to
`Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n)) ×
(G ⧸ Subgroup.connectedComponentOfOne G)`. -/
theorem IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_componentQuotient
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hG : IsLocallyEuclidean G) :
    ∃ (m n : ℕ), Nonempty
      (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
        Multiplicative (UnitAddTorus (Fin n)) ×
        (G ⧸ Subgroup.connectedComponentOfOne G)) := by
  have _ : LocallyConnectedSpace G := hG.locallyConnectedSpace
  let C_sub : Subgroup G := Subgroup.connectedComponentOfOne G
  let C_open : OpenSubgroup G := ⟨C_sub, isOpen_connectedComponent⟩
  have _ : LocallyCompactSpace C_sub := C_open.isClosed.locallyCompactSpace
  have _ : ConnectedSpace C_sub := by
    rw [connectedSpace_iff_univ]
    refine ⟨Set.univ_nonempty, ?_⟩
    have hpre : IsPreconnected ((Subtype.val : C_sub → G) '' Set.univ) := by
      rw [Set.image_univ, Subtype.range_coe_subtype]; exact isPreconnected_connectedComponent
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
  obtain ⟨m, n, ⟨eC⟩⟩ := IsLocallyEuclidean.exists_connected_euclidean_prod_torus
    (IsLocallyEuclidean.openSubgroup hG C_open)
  have hC_div : ∀ c : C_open, ∀ k : ℕ, k ≠ 0 → ∃ y : C_open, y ^ k = c := by
    intro c k hk
    let p := eC c
    obtain ⟨u, hu⟩ := SchwartzBruhat.divisible_euclidean_prod_torus m n
      (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2) hk
    have hu1 : k • u.1 = Multiplicative.toAdd p.1 := congrArg Prod.fst hu
    have hu2 : k • u.2 = Multiplicative.toAdd p.2 := congrArg Prod.snd hu
    refine ⟨eC.symm (Multiplicative.ofAdd u.1, Multiplicative.ofAdd u.2), eC.injective ?_⟩
    rw [map_pow, eC.apply_symm_apply]
    exact Prod.ext
      (by change Multiplicative.ofAdd (k • u.1) = p.1; rw [hu1, ofAdd_toAdd])
      (by change Multiplicative.ofAdd (k • u.2) = p.2; rw [hu2, ofAdd_toAdd])
  obtain ⟨eSplit⟩ := exists_continuousMulEquiv_prod_quotient_of_openSubgroup_divisible C_open hC_div
  let eProd : C_open × (G ⧸ C_open.toSubgroup) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin m)) ×
        Multiplicative (UnitAddTorus (Fin n)) ×
        (G ⧸ Subgroup.connectedComponentOfOne G) :=
    { toFun p := ((eC p.1).1, (eC p.1).2, p.2)
      invFun q := (eC.symm (q.1, q.2.1), q.2.2)
      left_inv p := Prod.ext (eC.symm_apply_apply p.1) rfl
      right_inv := by
        rintro ⟨q1, q2, q3⟩
        change ((eC (eC.symm (q1, q2))).1, (eC (eC.symm (q1, q2))).2, q3) = (q1, q2, q3)
        rw [eC.apply_symm_apply]
      map_mul' p₁ p₂ := by
        change ((eC (p₁.1 * p₂.1)).1, (eC (p₁.1 * p₂.1)).2, p₁.2 * p₂.2) = _
        rw [map_mul]; rfl
      continuous_toFun :=
        (continuous_fst.comp (eC.continuous.comp continuous_fst)).prodMk
          ((continuous_snd.comp (eC.continuous.comp continuous_fst)).prodMk continuous_snd)
      continuous_invFun :=
        (eC.symm.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd) }
  exact ⟨m, n, ⟨eSplit.trans eProd⟩⟩

/-- **Theorem D.1.4.2 (`(D.1.4.1)`), Structure Theorem for Locally Euclidean Hausdorff LCA Groups**:
every locally Euclidean Hausdorff locally compact abelian group `G : Type u` is topologically
isomorphic to
`Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n)) × D`
for some `m n : ℕ` and some discrete abelian topological group `D : Type u`. -/
theorem IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hG : IsLocallyEuclidean G) :
    ∃ (m n : ℕ) (D : Type u) (_ : CommGroup D) (_ : TopologicalSpace D)
      (_ : IsTopologicalGroup D) (_ : DiscreteTopology D),
      Nonempty (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin m)) ×
        Multiplicative (UnitAddTorus (Fin n)) × D) := by
  have _ : LocallyConnectedSpace G := hG.locallyConnectedSpace
  let D : Type u := G ⧸ Subgroup.connectedComponentOfOne G
  have hD_disc : DiscreteTopology D := QuotientGroup.discreteTopology isOpen_connectedComponent
  obtain ⟨m, n, ⟨e⟩⟩ :=
    IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_componentQuotient hG
  exact ⟨m, n, D, inferInstance, inferInstance, inferInstance, hD_disc, ⟨e⟩⟩

private def homeomorphMult (X : Type*) [TopologicalSpace X] : Multiplicative X ≃ₜ X where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

private theorem isFiniteDimRealLieGroup_euclidean_prod_torus_prod_discrete (m n : ℕ)
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [DiscreteTopology D] :
    IsFiniteDimRealLieGroup
      (Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n)) × D) := by
  let E := EuclideanSpace ℝ (Fin (m + n))
  let G₀ := Multiplicative E
  let G₁ := Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n))
  let eLp_mn := EuclideanSpace.equiv (Fin (m + n)) ℝ
  let eLp_m := EuclideanSpace.equiv (Fin m) ℝ
  let φ : G₀ →* G₁ :=
    { toFun x :=
        (Multiplicative.ofAdd (eLp_m.symm fun i : Fin m ↦ Multiplicative.toAdd x (Fin.castAdd n i)),
          Multiplicative.ofAdd fun j : Fin n ↦
            (Multiplicative.toAdd x (Fin.natAdd m j) : UnitAddCircle))
      map_one' := by
        refine Prod.ext (Multiplicative.toAdd.injective (eLp_m.injective (funext fun i ↦ ?_)))
          (Multiplicative.toAdd.injective (funext fun j ↦ ?_))
        · change (eLp_m (eLp_m.symm fun _ : Fin m ↦ (0 : ℝ))) i = (eLp_m 0) i
          rw [eLp_m.apply_symm_apply, map_zero]; rfl
        · simp
      map_mul' x y := by
        refine Prod.ext (Multiplicative.toAdd.injective (eLp_m.injective (funext fun i ↦ ?_)))
          (Multiplicative.toAdd.injective (funext fun j ↦ ?_))
        · change (eLp_m (eLp_m.symm fun k ↦
              Multiplicative.toAdd (x * y) (Fin.castAdd n k))) i =
            (eLp_m (eLp_m.symm (fun k ↦ Multiplicative.toAdd x (Fin.castAdd n k)) +
              eLp_m.symm (fun k ↦ Multiplicative.toAdd y (Fin.castAdd n k)))) i
          rw [eLp_m.apply_symm_apply, map_add, eLp_m.apply_symm_apply, eLp_m.apply_symm_apply]
          rfl
        · change ((Multiplicative.toAdd (x * y) (Fin.natAdd m j) : ℝ) : UnitAddCircle) =
            ((Multiplicative.toAdd x (Fin.natAdd m j) : ℝ) : UnitAddCircle) +
              ((Multiplicative.toAdd y (Fin.natAdd m j) : ℝ) : UnitAddCircle)
          rw [toAdd_mul, PiLp.add_apply, AddCircle.coe_add] }
  have hφ_cont : Continuous φ := Continuous.prodMk
    (continuous_ofAdd.comp (eLp_m.symm.continuous.comp
      (continuous_pi fun i ↦
        (continuous_apply (Fin.castAdd n i)).comp (eLp_mn.continuous.comp continuous_toAdd))))
    (continuous_ofAdd.comp (continuous_pi fun j ↦
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_apply (Fin.natAdd m j)).comp (eLp_mn.continuous.comp continuous_toAdd))))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, z⟩
    choose r hr using fun j : Fin n ↦ QuotientAddGroup.mk_surjective (Multiplicative.toAdd z j)
    let v : E := eLp_mn.symm (Fin.append (eLp_m (Multiplicative.toAdd u)) r)
    refine ⟨Multiplicative.ofAdd v, Prod.ext ?_ ?_⟩
    · apply Multiplicative.toAdd.injective; apply eLp_m.injective; ext i
      have hv_i : v (Fin.castAdd n i) = eLp_m (Multiplicative.toAdd u) i := by
        change (eLp_mn v) (Fin.castAdd n i) = _; dsimp only [v]
        rw [eLp_mn.apply_symm_apply, Fin.append_left]
      change (eLp_m (eLp_m.symm fun k ↦ v (Fin.castAdd n k))) i = eLp_m (Multiplicative.toAdd u) i
      rw [eLp_m.apply_symm_apply, hv_i]
    · apply Multiplicative.toAdd.injective; ext j
      have hv_j : v (Fin.natAdd m j) = r j := by
        change (eLp_mn v) (Fin.natAdd m j) = _; dsimp only [v]
        rw [eLp_mn.apply_symm_apply, Fin.append_right]
      change (v (Fin.natAdd m j) : UnitAddCircle) = Multiplicative.toAdd z j
      rw [hv_j, hr j]
  have hφ_open : IsOpenMap φ := by
    let eApp : (Fin m → ℝ) × (Fin n → ℝ) ≃ₜ (Fin (m + n) → ℝ) :=
      { toFun p := Fin.append p.1 p.2
        invFun w := (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j))
        left_inv p := Prod.ext (funext fun i ↦ Fin.append_left p.1 p.2 i)
          (funext fun j ↦ Fin.append_right p.1 p.2 j)
        right_inv w := funext fun k ↦ Fin.addCases (fun i ↦ Fin.append_left _ _ i)
          (fun j ↦ Fin.append_right _ _ j) k
        continuous_toFun := continuous_pi fun k ↦ by
          refine Fin.addCases (motive := fun k ↦
            Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 k)
            (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp_rw [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
          · simp_rw [Fin.append_right]; exact (continuous_apply j).comp continuous_snd
        continuous_invFun := (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i)).prodMk
          (continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j)) }
    let eG₀ : G₀ ≃ₜ (Fin m → ℝ) × (Fin n → ℝ) :=
      { toFun x := eApp.symm (eLp_mn (Multiplicative.toAdd x))
        invFun p := Multiplicative.ofAdd (eLp_mn.symm (eApp p))
        left_inv x := by simp
        right_inv p := by simp
        continuous_toFun := eApp.symm.continuous.comp (eLp_mn.continuous.comp continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp (eLp_mn.symm.continuous.comp eApp.continuous) }
    let eG₁ : (Fin m → ℝ) × UnitAddTorus (Fin n) ≃ₜ G₁ :=
      { toFun q := (Multiplicative.ofAdd (eLp_m.symm q.1), Multiplicative.ofAdd q.2)
        invFun y := (eLp_m (Multiplicative.toAdd y.1), Multiplicative.toAdd y.2)
        left_inv q := by simp
        right_inv y := by simp
        continuous_toFun :=
          (continuous_ofAdd.comp (eLp_m.symm.continuous.comp continuous_fst)).prodMk
            (continuous_ofAdd.comp continuous_snd)
        continuous_invFun :=
          (eLp_m.continuous.comp (continuous_toAdd.comp continuous_fst)).prodMk
            (continuous_toAdd.comp continuous_snd) }
    have hcomp : (φ : G₀ → G₁) =
        eG₁ ∘ Prod.map id (fun r : Fin n → ℝ ↦ fun j ↦ (r j : UnitAddCircle)) ∘ eG₀ := by
      ext x <;> rfl
    rw [hcomp]
    exact eG₁.isOpenMap.comp
      ((IsOpenMap.id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap).comp
        eG₀.isOpenMap)
  let N : Subgroup G₀ := φ.ker
  have _ : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    let U : Set G₀ := (homeomorphMult E).symm '' Metric.ball (0 : E) (1 / 2)
    have hpre : (((↑) : N → G₀) ⁻¹' U) = {1} := by
      ext y
      simp only [Set.mem_preimage, U, Set.mem_singleton_iff]
      refine ⟨fun ⟨v, hv, hvy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hv_eq : v = Multiplicative.toAdd y.1 := by
          have := congrArg (homeomorphMult E) hvy
          simpa [homeomorphMult] using this
        have hv' : ‖Multiplicative.toAdd y.1‖ < 1 / 2 := by
          have hb : v ∈ Metric.ball (0 : E) (1 / 2) := hv
          rw [Metric.mem_ball, dist_zero_right] at hb
          rwa [← hv_eq]
        have hφy : φ y.1 = 1 := y.2
        dsimp only [φ] at hφy
        apply Subtype.ext; apply Multiplicative.toAdd.injective; ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hy1_fst :
              eLp_m (Multiplicative.toAdd (φ y.1).1) i =
                eLp_m (Multiplicative.toAdd (1 : G₁).1) i :=
            congrFun (congrArg (fun x : G₁ ↦ eLp_m (Multiplicative.toAdd x.1)) hφy) i
          have hy1' : (eLp_m (eLp_m.symm fun l : Fin m ↦
              Multiplicative.toAdd y.1 (Fin.castAdd n l))) i = (eLp_m 0) i := hy1_fst
          rw [eLp_m.apply_symm_apply, map_zero] at hy1'
          exact hy1'
        · have hy1 := congrFun (Multiplicative.ofAdd.injective (congrArg Prod.snd hφy)) j
          obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
            ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy1)
          rw [zsmul_one] at hz
          have hc := (PiLp.norm_apply_le (Multiplicative.toAdd y.1) (Fin.natAdd m j)).trans_lt hv'
          rw [Real.norm_eq_abs, ← hz] at hc
          have hz0 : z = 0 := Int.abs_lt_one_iff.mp
            (by exact_mod_cast (hc.trans (by norm_num) : |(z : ℝ)| < 1))
          rw [← hz, hz0, Int.cast_zero]; rfl
      · refine ⟨(0 : E), Metric.mem_ball_self (by norm_num), ?_⟩
        rw [hy]
        rfl
    rw [← hpre]
    exact ((homeomorphMult E).isOpenMap _ Metric.isOpen_ball).preimage
      continuous_subtype_val
  let eQuotAlg : (G₀ ⧸ N) ≃* G₁ := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have heQuot_cont : Continuous eQuotAlg :=
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hφ_cont
  have heQuot_open : IsOpenMap eQuotAlg := by
    intro U hU
    have himg : eQuotAlg '' U = φ '' (QuotientGroup.mk ⁻¹' U) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨q, hq, hqy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨QuotientGroup.mk x, hx, hxy⟩⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨x, hq, hqy⟩
    rw [himg]; exact hφ_open _ (hU.preimage QuotientGroup.continuous_mk)
  let eQuot : (G₀ ⧸ N) ≃ₜ* G₁ :=
    ContinuousMulEquiv.mk'
      (Equiv.toHomeomorphOfContinuousOpen eQuotAlg.toEquiv heQuot_cont heQuot_open)
      (map_mul eQuotAlg)
  have _ : IsClosed (N : Set G₀) := isClosed_singleton.preimage hφ_cont
  have hQuot_lie : IsFiniteDimRealLieGroup (G₀ ⧸ N) :=
    ⟨inferInstance, m + n, Subgroup.instChartedSpaceDiscreteQuotient N,
      Subgroup.instLieGroupDiscreteQuotient N⟩
  obtain ⟨_, d₁, cs₁, hLie₁⟩ := hQuot_lie.of_continuousMulEquiv eQuot.symm
  let _ := cs₁
  have _ : LieGroup (𝓡 d₁) ∞ G₁ := hLie₁
  let GProd :=
    Multiplicative (EuclideanSpace ℝ (Fin m)) × Multiplicative (UnitAddTorus (Fin n)) × D
  have hp_loc : IsLocalHomeomorph (fun p : GProd ↦ (p.1, p.2.1)) := by
    rintro ⟨x₁, x₂, d₀⟩
    exact ⟨{
      toFun := fun p : GProd ↦ (p.1, p.2.1)
      invFun x := (x.1, x.2, d₀)
      source := Set.univ ×ˢ (Set.univ ×ˢ ({d₀} : Set D))
      target := Set.univ
      map_source' _ _ := Set.mem_univ _
      map_target' _ _ := ⟨Set.mem_univ _, Set.mem_univ _, rfl⟩
      left_inv' _ hp := Prod.ext rfl (Prod.ext rfl hp.2.2.symm)
      right_inv' _ _ := Prod.ext rfl rfl
      open_source := isOpen_univ.prod (isOpen_univ.prod (isOpen_discrete {d₀}))
      open_target := isOpen_univ
      continuousOn_toFun :=
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      continuousOn_invFun :=
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn },
      ⟨Set.mem_univ _, Set.mem_univ _, rfl⟩, rfl⟩
  let csProd : ChartedSpace (EuclideanSpace ℝ (Fin d₁)) GProd :=
    hp_loc.chartedSpaceComap (H := EuclideanSpace ℝ (Fin d₁))
  have hLie_prod : HasSmoothRealLieStructure d₁ GProd csProd := by
    rw [hasSmoothRealLieStructure_iff]
    exact hp_loc.lieGroup_chartedSpaceComap (I := 𝓡 d₁) (n := ∞) fun p₁ p₂ ↦
      Prod.ext rfl rfl
  exact ⟨inferInstance, d₁, csProd, hLie_prod⟩

/-- Every locally Euclidean Hausdorff locally compact abelian group admits a finite-dimensional
smooth real Lie group structure. -/
theorem IsLocallyEuclidean.isFiniteDimRealLieGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hG : IsLocallyEuclidean G) :
    IsFiniteDimRealLieGroup G := by
  obtain ⟨m, n, D, _, _, _, _, ⟨e⟩⟩ :=
    IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete hG
  exact (isFiniteDimRealLieGroup_euclidean_prod_torus_prod_discrete m n).of_continuousMulEquiv e

/-- Every locally Euclidean Hausdorff locally compact abelian group has no small subgroups. -/
theorem IsLocallyEuclidean.hasNoSmallSubgroups {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hG : IsLocallyEuclidean G) :
    HasNoSmallSubgroups G :=
  (IsLocallyEuclidean.isFiniteDimRealLieGroup hG).hasNoSmallSubgroups

end TopologicalGroup

/-! ### Section 4: Concrete Positive and Sharpness Witnesses -/

namespace TopologicalGroup

/-- Positive witness: `Multiplicative ℝ × Circle` is a locally Euclidean Hausdorff locally compact
abelian group, hence has no small subgroups and admits a finite-dimensional smooth real Lie group
structure. -/
theorem locallyEuclidean_witness_real_prod_circle :
    TopologicalSpace.IsLocallyEuclidean (Multiplicative ℝ × Circle) ∧
      HasNoSmallSubgroups (Multiplicative ℝ × Circle) ∧
      IsFiniteDimRealLieGroup (Multiplicative ℝ × Circle) := by
  let e1 : Multiplicative ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (homeomorphMult ℝ).trans
      ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toHomeomorph)
  let e : Multiplicative ℝ × Circle ≃ₜ
      EuclideanSpace ℝ (Fin 1) × UnitAddTorus (Fin 1) :=
    e1.prodCongr
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.trans
        (Homeomorph.funUnique (Fin 1) UnitAddCircle).symm)
  have hEuc : TopologicalSpace.IsLocallyEuclidean (Multiplicative ℝ × Circle) :=
    ⟨2, ((TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace 1).prod
      (TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus 1)).of_homeomorph e.symm⟩
  exact ⟨hEuc, IsLocallyEuclidean.hasNoSmallSubgroups hEuc,
    IsLocallyEuclidean.isFiniteDimRealLieGroup hEuc⟩

/-- Sharpness witness: the Cantor group `CantorGroup` fails `HasNoSmallSubgroups`, hence is not
locally Euclidean. -/
theorem not_isLocallyEuclidean_cantorGroup :
    ¬ TopologicalSpace.IsLocallyEuclidean CantorGroup := fun h ↦
  not_hasNoSmallSubgroups_cantorGroup (IsLocallyEuclidean.hasNoSmallSubgroups h)

end TopologicalGroup

end
