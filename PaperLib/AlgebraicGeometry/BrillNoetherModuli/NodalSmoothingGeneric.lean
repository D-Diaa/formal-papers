/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveSyntomic
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LocalNodeLift
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalTangentMap
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DvrSmoothingRank
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.RingTheory.Smooth.Jacobian
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Fitting Ideal Annihilation and Generic-Fiber Smoothness (Pillar 4b)

Given the syntomic algebraized projective deformation `𝒳 = Proj (formalHomogIdeal L)` over
`R = k⟦t⟧` from `FormalCurveSyntomic` associated to a smoothing normal section `(ξ₀, ξ₁)`, this
module proves:

1. **Fitting ideal annihilation of `t` at every node**
   (`exists_notMem_mul_X_mem_fittingIdeal_at_node`): at each singular maximal ideal `m` of chart 0,
   combining `LocalNodeLift.local_lci_node_of_fittingIdeal_ne_top`,
   `ArtinTorsorLift.firstOrderLift_coeff_eq`, `DvrSmoothingRank.ideal_eq_of_map_quotient_eq`, and
   `DvrSmoothingRank.algebraMap_mem_fittingIdeal_of_node_smoothing` yields `s ∉ M_B` with
   `s * t ∈ Fitt₁(Ω[B₀⁄R])`.
2. **Generic fiber smoothness** (`smoothOfRelativeDimension_one_genericFiber`):
   any singular point of `𝒳_η` specializes in the proper total space `𝒳` to a singular point of
   `𝒳₀ ⊆ U₀`, where `s * t ∈ Fitt₁(Ω[B₀⁄R])` forces `t` to vanish on the generic point —
   contradiction. Thus `Sing(𝒳_η/K) = ∅`, hence `SmoothOfRelativeDimension 1` on the generic fiber.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open IsLocalRing KaehlerDifferential

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.BrillNoetherModuli

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Section 3: Fitting Ideal Annihilation of `t` at Every Nodal Point -/

section NodeFittingIdeal

variable {k : Type u} [Field k]

/-- A polynomial over `PowerSeries k` whose constant-coefficient reduction vanishes is divisible
by `MvPolynomial.C PowerSeries.X`. -/
private lemma exists_C_X_mul_of_map_constantCoeff_eq_zero {r : ℕ}
    (f : MvPolynomial (Fin r) (PowerSeries k))
    (hf : MvPolynomial.map PowerSeries.constantCoeff f = 0) :
    ∃ h : MvPolynomial (Fin r) (PowerSeries k), f = MvPolynomial.C PowerSeries.X * h := by
  classical
  have hdvd : ∀ s : Fin r →₀ ℕ, PowerSeries.X ∣ f.coeff s := fun s => by
    rw [PowerSeries.X_dvd_iff]
    have h1 := congrArg (fun p : MvPolynomial (Fin r) k => p.coeff s) hf
    rwa [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h1
  choose q hq using hdvd
  let h : MvPolynomial (Fin r) (PowerSeries k) :=
    ∑ s ∈ f.support, MvPolynomial.monomial s (q s)
  refine ⟨h, ?_⟩
  ext s
  rw [MvPolynomial.coeff_C_mul]
  dsimp only [h]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hs : s ∈ f.support
  · rw [ite_eq_left hs, ← hq s]
  · rw [ite_eq_right hs, mul_zero, MvPolynomial.notMem_support_iff.mp hs]

/-- If `Ω[A⁄R]` has a finite basis of size `r`, then `Ω[(A ⧸ J)⁄R]` is a finite `A ⧸ J`-module. -/
private lemma moduleFinite_kaehlerDifferential_quotient {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {r : ℕ} (b : Module.Basis (Fin r) A Ω[A⁄R]) (J : Ideal A) :
    Module.Finite (A ⧸ J) Ω[(A ⧸ J)⁄R] := by
  have _ : Module.Finite A Ω[A⁄R] := Module.Finite.of_basis b
  have _ : Module.Finite A Ω[(A ⧸ J)⁄R] :=
    Module.Finite.of_surjective (KaehlerDifferential.map R R A (A ⧸ J))
      (KaehlerDifferential.map_surjective_of_surjective R R A (A ⧸ J)
        Ideal.Quotient.mk_surjective)
  exact Module.Finite.of_restrictScalars_finite A (A ⧸ J) _

/-- Localization commutes with quotienting by an ideal `I ≤ M`:
`A_M ⧸ I A_M ≃ₐ[R] (A ⧸ I)_{M/I}`. -/
private noncomputable def localizationQuotientAlgEquiv {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (I M : Ideal A) [M.IsPrime] (hIM : I ≤ M) :
    have _ : (M.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    (Localization.AtPrime M ⧸ I.map (algebraMap A (Localization.AtPrime M))) ≃ₐ[R]
      Localization.AtPrime (M.map (Ideal.Quotient.mk I)) := by
  have _ : (M.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let B := A ⧸ I
  let M_B := M.map (Ideal.Quotient.mk I)
  let Q := Localization.AtPrime M
  let B_loc := Localization.AtPrime M_B
  let I_Q : Ideal Q := I.map (algebraMap A Q)
  have hmk_MB : ∀ s : M.primeCompl, IsUnit (algebraMap B B_loc (Ideal.Quotient.mk I s.1)) := by
    intro ⟨s, hs⟩
    have hmem_compl : Ideal.Quotient.mk I s ∈ M_B.primeCompl := fun hmem => by
      change Ideal.Quotient.mk I s ∈ M.map (Ideal.Quotient.mk I) at hmem
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
      obtain ⟨w, hw, hws⟩ := hmem
      have hdiff : s - w ∈ I := Ideal.Quotient.eq.mp hws.symm
      exact hs (by simpa using Ideal.add_mem M (hIM hdiff) hw)
    exact IsLocalization.map_units B_loc (⟨Ideal.Quotient.mk I s, hmem_compl⟩ : M_B.primeCompl)
  let φ_to : Q →+* B_loc :=
    IsLocalization.lift (M := M.primeCompl)
      (g := (algebraMap B B_loc).comp (Ideal.Quotient.mk I)) hmk_MB
  have hI_Q_le : I_Q ≤ RingHom.ker φ_to := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change φ_to (algebraMap A Q f) = 0
    rw [IsLocalization.lift_eq, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let to_loc : (Q ⧸ I_Q) →+* B_loc := Ideal.Quotient.lift I_Q φ_to hI_Q_le
  let q_from : B →+* (Q ⧸ I_Q) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk I_Q).comp (algebraMap A Q)) fun f hf => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hf
  have hq_units : ∀ s : M_B.primeCompl, IsUnit (q_from s.1) := by
    intro ⟨b, hb⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hp : p ∈ M.primeCompl := fun hpM => hb (Ideal.mem_map_of_mem _ hpM)
    exact (IsLocalization.map_units Q (⟨p, hp⟩ : M.primeCompl)).map (Ideal.Quotient.mk I_Q)
  let from_loc : B_loc →+* (Q ⧸ I_Q) := IsLocalization.lift (M := M_B.primeCompl) hq_units
  have hto_mk : ∀ z : Q, to_loc (Ideal.Quotient.mk I_Q z) = φ_to z := fun _ => rfl
  have h_left_inv : from_loc.comp to_loc = RingHom.id (Q ⧸ I_Q) := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext M.primeCompl
    apply RingHom.ext
    intro p
    change from_loc (to_loc (Ideal.Quotient.mk I_Q (algebraMap A Q p))) =
      Ideal.Quotient.mk I_Q (algebraMap A Q p)
    rw [hto_mk]
    dsimp only [φ_to, from_loc, q_from]
    rw [IsLocalization.lift_eq, RingHom.comp_apply,
      IsLocalization.lift_eq, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have h_right_inv : to_loc.comp from_loc = RingHom.id B_loc := by
    apply IsLocalization.ringHom_ext M_B.primeCompl
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    change to_loc (from_loc (algebraMap B B_loc (Ideal.Quotient.mk I p))) =
      algebraMap B B_loc (Ideal.Quotient.mk I p)
    dsimp only [from_loc, q_from]
    rw [IsLocalization.lift_eq, Ideal.Quotient.lift_mk, RingHom.comp_apply, hto_mk]
    dsimp only [φ_to]
    rw [IsLocalization.lift_eq, RingHom.comp_apply]
  exact AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofRingHom to_loc from_loc h_right_inv h_left_inv) fun a => by
    change to_loc (Ideal.Quotient.mk I_Q (algebraMap R Q a)) = algebraMap R B_loc a
    rw [IsScalarTower.algebraMap_apply R A Q, IsScalarTower.algebraMap_apply R B B_loc, hto_mk]
    dsimp only [φ_to]
    rw [IsLocalization.lift_eq, RingHom.comp_apply]; rfl

/-- Abstract local-ring step invoking `algebraMap_mem_fittingIdeal_of_node_smoothing` without
unfolding `Localization.AtPrime`. -/
private lemma algebraMap_mem_fittingIdeal_of_lifts_local
    {r : ℕ}
    {Q_R Q₀ : Type u} [CommRing Q_R] [IsLocalRing Q_R] [Algebra (PowerSeries k) Q_R]
    [CommRing Q₀] [Algebra k Q₀]
    (π_Q : Q_R →+* Q₀) (hπQ_surj : Function.Surjective π_Q)
    (hker_πQ : RingHom.ker π_Q = Ideal.span {algebraMap (PowerSeries k) Q_R PowerSeries.X})
    (hπQ_alg : ∀ f : PowerSeries k,
      π_Q (algebraMap (PowerSeries k) Q_R f) = algebraMap k Q₀ (PowerSeries.constantCoeff f))
    (ht_mem_M : algebraMap (PowerSeries k) Q_R PowerSeries.X ∈ IsLocalRing.maximalIdeal Q_R)
    {G : Fin (r - 2) → Q_R} {g_Q : Fin (r - 2) → Q₀}
    (hG_red : ∀ i, π_Q (G i) = g_Q i) (hGm : ∀ i, G i ∈ IsLocalRing.maximalIdeal Q_R)
    {G' : Q_R} {g'_Q : Q₀} (hG'_red : π_Q G' = g'_Q)
    {Y : Fin 2 → Q_R} {y : Fin 2 → Q₀} (hY_red : ∀ j, π_Q (Y j) = y j)
    (b_QR : Module.Basis (Fin (r - 2) ⊕ Fin 2) Q_R Ω[Q_R⁄PowerSeries k])
    (hb_QR : ∀ s, b_QR s = D (PowerSeries k) Q_R (Sum.elim G Y s))
    [Module.Finite (Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))
      Ω[(Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))⁄PowerSeries k]]
    {q_W u_W : Q_R ⧸ Ideal.span (Set.range G)}
    (hu_W : IsUnit u_W)
    (hq_W : q_W ∈ Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span (Set.range G)) ∘ Y)) ^ 2)
    (hG'_W : Ideal.Quotient.mk (Ideal.span (Set.range G)) G' =
      q_W + algebraMap (PowerSeries k) (Q_R ⧸ Ideal.span (Set.range G)) PowerSeries.X * u_W)
    [IsLocalRing (Q₀ ⧸ Ideal.span (Set.range g_Q))]
    (bW₀ : Module.Basis (Fin 2) (Q₀ ⧸ Ideal.span (Set.range g_Q))
      Ω[(Q₀ ⧸ Ideal.span (Set.range g_Q))⁄k])
    (hmW₀ : IsLocalRing.maximalIdeal (Q₀ ⧸ Ideal.span (Set.range g_Q)) =
      Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span (Set.range g_Q)) ∘ y)))
    (hbW₀ : ∀ j : Fin 2, bW₀ j = D k (Q₀ ⧸ Ideal.span (Set.range g_Q))
      (Ideal.Quotient.mk (Ideal.span (Set.range g_Q)) (y j)))
    (hjac₀ : Ideal.span (insert (Ideal.Quotient.mk (Ideal.span (Set.range g_Q)) g'_Q)
      (Set.range fun j => (bW₀.coord j).compDer (D k (Q₀ ⧸ Ideal.span (Set.range g_Q)))
        (Ideal.Quotient.mk (Ideal.span (Set.range g_Q)) g'_Q))) =
      IsLocalRing.maximalIdeal (Q₀ ⧸ Ideal.span (Set.range g_Q))) :
    algebraMap (PowerSeries k) (Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))
      PowerSeries.X ∈
      fittingIdeal (Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))
        Ω[(Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))⁄PowerSeries k] 1 := by
  let R := PowerSeries k
  let Jg_R : Ideal Q_R := Ideal.span (Set.range G)
  let W_R := Q_R ⧸ Jg_R
  let Jg₀ : Ideal Q₀ := Ideal.span (Set.range g_Q)
  let W₀ := Q₀ ⧸ Jg₀
  have hJg_ker : Jg_R ≤ RingHom.ker ((Ideal.Quotient.mk Jg₀).comp π_Q) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        hG_red i]
      exact Ideal.subset_span ⟨i, rfl⟩)
  let q₀_ring : W_R →+* W₀ :=
    Ideal.Quotient.lift Jg_R ((Ideal.Quotient.mk Jg₀).comp π_Q) fun _ hx => hJg_ker hx
  let _ : Algebra R k := PowerSeries.constantCoeff.toAlgebra
  let _ : Algebra R W₀ := ((algebraMap k W₀).comp (algebraMap R k)).toAlgebra
  have _ : IsScalarTower R k W₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q₀ : W_R →ₐ[R] W₀ :=
    { q₀_ring with
      commutes' := fun f => by
        change Ideal.Quotient.mk Jg₀ (π_Q (algebraMap R Q_R f)) =
          algebraMap k W₀ (PowerSeries.constantCoeff f)
        rw [hπQ_alg f]; rfl }
  have hq₀_surj : Function.Surjective q₀ := fun w => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨w', rfl⟩ := hπQ_surj z
    exact ⟨Ideal.Quotient.mk Jg_R w', rfl⟩
  have hq₀_ker : RingHom.ker (q₀ : W_R →+* W₀) = Ideal.span {algebraMap R W_R PowerSeries.X} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
      change Ideal.Quotient.mk Jg₀ (π_Q z) = 0 at hw
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, hc⟩ := hw
      choose cL hcL using fun i => hπQ_surj (c i)
      have hker_diff : z - ∑ i, cL i * G i ∈ RingHom.ker π_Q := by
        rw [RingHom.mem_ker, map_sub, map_sum]
        have hsum_eq : ∑ i, π_Q (cL i * G i) = π_Q z := by
          rw [← hc]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hcL i, hG_red i]
        rw [hsum_eq, sub_self]
      rw [hker_πQ, Ideal.mem_span_singleton] at hker_diff
      obtain ⟨d, hd⟩ := hker_diff
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk Jg_R d, ?_⟩
      have hmk_sum : Ideal.Quotient.mk Jg_R (∑ i, cL i * G i) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hz_eq : Ideal.Quotient.mk Jg_R z =
          Ideal.Quotient.mk Jg_R (algebraMap R Q_R PowerSeries.X * d) := by
        rw [← hd, map_sub, hmk_sum, sub_zero]
      rw [hz_eq, map_mul]; rfl
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Ideal.Quotient.mk Jg₀ (π_Q (algebraMap R Q_R PowerSeries.X)) = 0
      have ht0 : π_Q (algebraMap R Q_R PowerSeries.X) = 0 :=
        RingHom.mem_ker.mp (hker_πQ ▸ Ideal.subset_span rfl)
      rw [ht0, map_zero]
  exact algebraMap_mem_fittingIdeal_of_node_smoothing ht_mem_M hGm b_QR hb_QR hu_W hq_W hG'_W q₀
    hq₀_surj hq₀_ker bW₀
    (fun j => by
      rw [hbW₀ j]; congr 1
      exact congrArg (Ideal.Quotient.mk Jg₀) (hY_red j).symm)
    (by
      have hG'_q0 : q₀ (Ideal.Quotient.mk Jg_R G') = Ideal.Quotient.mk Jg₀ g'_Q := by
        change Ideal.Quotient.mk Jg₀ (π_Q G') = _
        rw [hG'_red]
      have hY_q0 : (fun j : Fin 2 => q₀ (Ideal.Quotient.mk Jg_R (Y j))) =
          (Ideal.Quotient.mk Jg₀ ∘ y) := funext fun j => by
        change Ideal.Quotient.mk Jg₀ (π_Q (Y j)) = Ideal.Quotient.mk Jg₀ (y j)
        rw [hY_red j]
      rwa [hG'_q0, hY_q0, ← hmW₀])

/-- Abstract localization clearing step from an `R`-algebra equivalence `Q_quot ≃ₐ[R] B_{M_B}`. -/
private lemma exists_notMem_mul_X_mem_fittingIdeal_of_local_equiv
    {R B₀ Q_quot : Type u} [CommRing R] [CommRing B₀] [CommRing Q_quot]
    [Algebra R B₀] [Algebra R Q_quot]
    [Module.Finite B₀ Ω[B₀⁄R]] [Module.Finite Q_quot Ω[Q_quot⁄R]]
    (M_B : Ideal B₀) [M_B.IsPrime]
    (e_all : Q_quot ≃ₐ[R] Localization.AtPrime M_B)
    {x : R} (hfit : algebraMap R Q_quot x ∈ fittingIdeal Q_quot Ω[Q_quot⁄R] 1) :
    ∃ s : B₀, s ∉ M_B ∧ s * algebraMap R B₀ x ∈ fittingIdeal B₀ Ω[B₀⁄R] 1 := by
  have _ : Module.Finite (Localization.AtPrime M_B) Ω[(Localization.AtPrime M_B)⁄R] :=
    Module.Finite.equiv (KaehlerDifferential.isBaseChange_of_formallyEtale R B₀
      (Localization.AtPrime M_B)).equiv
  have hfit_Bloc : algebraMap R (Localization.AtPrime M_B) x ∈
      (fittingIdeal B₀ Ω[B₀⁄R] 1).map (algebraMap B₀ (Localization.AtPrime M_B)) := by
    rw [← (KaehlerDifferential.isBaseChange_of_formallyEtale R B₀
      (Localization.AtPrime M_B)).fittingIdeal_eq_map 1,
      fittingIdeal_kaehlerDifferential_eq_map_algEquiv e_all 1, ← e_all.commutes x]
    exact Ideal.mem_map_of_mem _ hfit
  rw [IsScalarTower.algebraMap_apply R B₀ (Localization.AtPrime M_B),
    IsLocalization.algebraMap_mem_map_algebraMap_iff M_B.primeCompl
      (Localization.AtPrime M_B)] at hfit_Bloc
  obtain ⟨s, hs, hmem⟩ := hfit_Bloc
  exact ⟨s, hs, hmem⟩

/-- Abstract Nakayama basis lift of `(dG, dY)` on a local ring `Q_R` from its quotient `Q₀`. -/
private lemma exists_basis_of_lifts_local
    {R Q_R Q₀ : Type u} [CommRing R] [CommRing Q_R] [IsLocalRing Q_R]
    [Algebra R Q_R] [CommRing Q₀] [IsLocalRing Q₀] [Algebra k Q₀]
    [Algebra R k] [Algebra R Q₀] [IsScalarTower R k Q₀] {r : ℕ} (hr : 2 ≤ r)
    (π_Q : Q_R →ₐ[R] Q₀) (hπQ_surj : Function.Surjective π_Q) [IsLocalHom (π_Q : Q_R →+* Q₀)]
    (b_R : Module.Basis (Fin r) Q_R Ω[Q_R⁄R]) {x_R : Fin r → Q_R}
    (hb_R : ∀ i, b_R i = D R Q_R (x_R i))
    (b₀ : Module.Basis (Fin r) Q₀ Ω[Q₀⁄k]) (hb₀ : ∀ i, b₀ i = D k Q₀ (π_Q (x_R i)))
    {G : Fin (r - 2) → Q_R} {Y : Fin 2 → Q_R}
    (hli : LinearIndependent (ResidueField Q₀)
      (fun (s : Fin (r - 2) ⊕ Fin 2) (l : Fin r) =>
        residue Q₀ ((b₀.coord l).compDer (D k Q₀) (π_Q (Sum.elim G Y s))))) :
    ∃ b_QR : Module.Basis (Fin (r - 2) ⊕ Fin 2) Q_R Ω[Q_R⁄R],
      ∀ s, b_QR s = D R Q_R (Sum.elim G Y s) := by
  have hcompDer : ∀ (l : Fin r) (z : Q_R),
      π_Q ((b_R.coord l).compDer (D R Q_R) z) =
        (b₀.coord l).compDer (D k Q₀) (π_Q z) :=
    map_coord_compDer_eq_of_quotient π_Q b_R hb_R b₀ hb₀
  let e_res : ResidueField Q_R ≃+* ResidueField Q₀ :=
    RingEquiv.ofBijective (IsLocalRing.ResidueField.map (π_Q : Q_R →+* Q₀))
      ⟨RingHom.injective _, fun y => by
        obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
        obtain ⟨w, rfl⟩ := hπQ_surj z
        exact ⟨IsLocalRing.residue Q_R w, by simp⟩⟩
  have hli_R : LinearIndependent (ResidueField Q_R)
      (fun (s : Fin (r - 2) ⊕ Fin 2) (l : Fin r) =>
        residue Q_R (b_R.coord l (D R Q_R (Sum.elim G Y s)))) := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hsum s
    apply e_res.injective
    rw [map_zero]
    have hsum0 : ∑ i, e_res (coeffs i) • (fun l : Fin r =>
        residue Q₀ ((b₀.coord l).compDer (D k Q₀) (π_Q (Sum.elim G Y i)))) = 0 := by
      ext l
      have hl := congrArg (fun f : Fin r → ResidueField Q_R => e_res (f l)) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
        map_mul, map_zero] at hl ⊢
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hl
      congr 1
      change e_res (residue Q_R ((b_R.coord l).compDer (D R Q_R) (Sum.elim G Y i))) = _
      have hmap_res : ∀ a : Q_R, e_res (residue Q_R a) = residue Q₀ (π_Q a) := fun a => rfl
      rw [hmap_res, hcompDer]
    exact Fintype.linearIndependent_iff.1 hli (fun i => e_res (coeffs i)) hsum0 s
  have hcard : Fintype.card (Fin (r - 2) ⊕ Fin 2) = Fintype.card (Fin r) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  exact IsLocalRing.exists_basis_of_linearIndependent_residue_coord b_R hcard hli_R

/-- Auxiliary local-algebra step: given lifts `G_poly`, `G'_poly = ι_C g' + t * H_poly` in `I_R`
with `H_poly ∉ M`, `B₀ = P_R / I_R` flat over `R = k⟦t⟧`, and the special-fiber nodal Jacobian
presentation `(g, g', y)`, produces `s ∉ M_B` with `s * t ∈ Fitt₁(Ω[B₀⁄R])`. -/
private lemma exists_notMem_mul_X_mem_fittingIdeal_of_lifts
    {r : ℕ} (hr : 2 ≤ r)
    {I₀ : Ideal (MvPolynomial (Fin r) k)}
    {I_R : Ideal (MvPolynomial (Fin r) (PowerSeries k))}
    (hI_R_map_πc : I_R.map (MvPolynomial.map PowerSeries.constantCoeff) = I₀)
    (hFlat : Module.Flat (PowerSeries k) (MvPolynomial (Fin r) (PowerSeries k) ⧸ I_R))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    {g : Fin (r - 2) → MvPolynomial (Fin r) k} {g' : MvPolynomial (Fin r) k}
    {y : Fin 2 → Localization.AtPrime m}
    (hg'_sq : algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' ∈
      Ideal.span (Set.range y) ^ 2)
    (hI₀_loc : I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
        Ideal.span {algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'})
    (hW₀loc : IsLocalRing (Localization.AtPrime m ⧸
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g))))
    (bW₀ : Module.Basis (Fin 2) (Localization.AtPrime m ⧸
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)))
      Ω[(Localization.AtPrime m ⧸
        Ideal.span (Set.range
          (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)))⁄k])
    (hmW₀ : maximalIdeal (Localization.AtPrime m ⧸
        Ideal.span (Set.range
          (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g))) =
      Ideal.span (Set.range (Ideal.Quotient.mk _ ∘ y)))
    (hbW₀ : ∀ j : Fin 2, bW₀ j = D k _ (Ideal.Quotient.mk _ (y j)))
    (hjac₀ : Ideal.span (insert (Ideal.Quotient.mk _
        (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'))
        (Set.range fun j => (bW₀.coord j).compDer (D k _)
          (Ideal.Quotient.mk _
            (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g')))) =
      maximalIdeal _)
    {c_coord : Fin r → k}
    (b₀ : Module.Basis (Fin r) (Localization.AtPrime m) Ω[(Localization.AtPrime m)⁄k])
    (hb₀ : ∀ i : Fin r, b₀ i = D k (Localization.AtPrime m)
      (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)
        (MvPolynomial.X i - MvPolynomial.C (c_coord i))))
    (hli_gy : LinearIndependent (ResidueField (Localization.AtPrime m))
      (fun (s : Fin (r - 2) ⊕ Fin 2) (l : Fin r) =>
        residue (Localization.AtPrime m) ((b₀.coord l).compDer (D k (Localization.AtPrime m))
          (Sum.elim (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g) y s))))
    {G_poly : Fin (r - 2) → MvPolynomial (Fin r) (PowerSeries k)}
    {G'_poly H_poly : MvPolynomial (Fin r) (PowerSeries k)}
    (hG_mem : ∀ i, G_poly i ∈ I_R)
    (hG_red : ∀ i, MvPolynomial.map PowerSeries.constantCoeff (G_poly i) = g i)
    (hG'_mem : G'_poly ∈ I_R)
    (hG'_red : MvPolynomial.map PowerSeries.constantCoeff G'_poly = g')
    (hG'_decomp :
      G'_poly = MvPolynomial.map PowerSeries.C g' + MvPolynomial.C PowerSeries.X * H_poly)
    (hH_notM : H_poly ∉ m.comap (MvPolynomial.map PowerSeries.constantCoeff)) :
    let R := PowerSeries k
    let B₀ := MvPolynomial (Fin r) R ⧸ I_R
    let M_B : Ideal B₀ :=
      (m.comap (MvPolynomial.map PowerSeries.constantCoeff)).map (Ideal.Quotient.mk I_R)
    ∃ s : B₀, s ∉ M_B ∧
      s * algebraMap R B₀ PowerSeries.X ∈ fittingIdeal B₀ Ω[B₀⁄R] 1 := by
  classical
  let R := PowerSeries k
  let P₀ := MvPolynomial (Fin r) k
  let P_R := MvPolynomial (Fin r) R
  let B₀ := P_R ⧸ I_R
  let Q₀ := Localization.AtPrime m
  let π_c : P_R →+* P₀ := MvPolynomial.map PowerSeries.constantCoeff
  let ι_C : P₀ →+* P_R := MvPolynomial.map PowerSeries.C
  have hπc_ιC : π_c.comp ι_C = RingHom.id P₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change π_c (ι_C (MvPolynomial.C c)) = MvPolynomial.C c
      dsimp only [π_c, ι_C]
      rw [MvPolynomial.map_C, MvPolynomial.map_C, PowerSeries.constantCoeff_C]
    · intro a
      change π_c (ι_C (MvPolynomial.X a)) = MvPolynomial.X a
      dsimp only [π_c, ι_C]
      rw [MvPolynomial.map_X, MvPolynomial.map_X]
  have hπc_ιC_apply : ∀ p : P₀, π_c (ι_C p) = p := fun p => by
    simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hπc_ιC p
  have hπc_surj : Function.Surjective π_c := fun p => ⟨ι_C p, hπc_ιC_apply p⟩
  let M : Ideal P_R := m.comap π_c
  have _ : M.IsMaximal := Ideal.comap_isMaximal_of_surjective π_c hπc_surj
  let M_B : Ideal B₀ := M.map (Ideal.Quotient.mk I_R)
  let Q_R := Localization.AtPrime M
  -- Build local ring homs `π_Q : Q_R →+* Q₀` and `ι_Q : Q₀ →+* Q_R` with `ker π_Q = (t)`.
  let π_Q : Q_R →+* Q₀ := Localization.localRingHom M m π_c rfl
  have hM_comap : M.comap ι_C = m := by
    ext p; change π_c (ι_C p) ∈ m ↔ p ∈ m
    rw [hπc_ιC_apply p]
  let ι_Q : Q₀ →+* Q_R := Localization.localRingHom m M ι_C hM_comap.symm
  have hπQ_ιQ : π_Q.comp ι_Q = RingHom.id Q₀ := by
    apply IsLocalization.ringHom_ext m.primeCompl
    apply RingHom.ext
    intro p
    change π_Q (ι_Q (algebraMap P₀ Q₀ p)) = algebraMap P₀ Q₀ p
    rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
    exact congrArg (algebraMap P₀ Q₀) (hπc_ιC_apply p)
  have hπQ_ιQ_apply : ∀ z : Q₀, π_Q (ι_Q z) = z := fun z => by
    simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hπQ_ιQ z
  have hπQ_surj : Function.Surjective π_Q := fun z => ⟨ι_Q z, hπQ_ιQ_apply z⟩
  have hker_πQ : RingHom.ker π_Q = Ideal.span {algebraMap R Q_R PowerSeries.X} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨f, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
      rw [RingHom.mem_ker] at hz
      have hπ_mk : π_Q (IsLocalization.mk' Q_R f ⟨s, hs⟩) =
          IsLocalization.mk' Q₀ (π_c f) ⟨π_c s, hs⟩ :=
        Localization.localRingHom_mk' M m π_c rfl f ⟨s, hs⟩
      rw [hπ_mk, IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨⟨u, hu⟩, huf⟩ := hz
      have hu_ne : u ≠ 0 := fun h0 => hu (h0 ▸ m.zero_mem)
      have hπf : π_c f = 0 := (mul_eq_zero.mp huf).resolve_left hu_ne
      obtain ⟨h, rfl⟩ := exists_C_X_mul_of_map_constantCoeff_eq_zero f hπf
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' Q_R h ⟨s, hs⟩, ?_⟩
      rw [IsScalarTower.algebraMap_apply R P_R Q_R, MvPolynomial.algebraMap_eq,
        IsLocalization.mul_mk'_eq_mk'_of_mul]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        IsScalarTower.algebraMap_apply R P_R Q_R, Localization.localRingHom_to_map,
        MvPolynomial.algebraMap_eq]
      change algebraMap P₀ Q₀ (MvPolynomial.map PowerSeries.constantCoeff
        (MvPolynomial.C PowerSeries.X)) = 0
      rw [MvPolynomial.map_C, PowerSeries.constantCoeff_X, map_zero, map_zero]
  have ht_mem_M : algebraMap R Q_R PowerSeries.X ∈ maximalIdeal Q_R := by
    rw [IsScalarTower.algebraMap_apply R P_R Q_R,
      ← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
    refine Ideal.mem_map_of_mem _ ?_
    change π_c (MvPolynomial.C PowerSeries.X) ∈ m
    rw [MvPolynomial.map_C, PowerSeries.constantCoeff_X, map_zero]
    exact m.zero_mem
  -- Identify `Q_R ⧸ I_R Q_R` with `Localization.AtPrime M_B` and prove `I_R Q_R = (G, G')`.
  have hI_R_le_M : I_R ≤ M := by
    intro f hf
    change π_c f ∈ m
    exact hIm (hI_R_map_πc ▸ Ideal.mem_map_of_mem π_c hf)
  have hMB_prime : M_B.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let B_loc := Localization.AtPrime M_B
  let I_Q : Ideal Q_R := I_R.map (algebraMap P_R Q_R)
  let e_loc : (Q_R ⧸ I_Q) ≃ₐ[R] B_loc := localizationQuotientAlgEquiv I_R M hI_R_le_M
  let G : Fin (r - 2) → Q_R := fun i => algebraMap P_R Q_R (G_poly i)
  let G' : Q_R := algebraMap P_R Q_R G'_poly
  let Y : Fin 2 → Q_R := fun j => ι_Q (y j)
  let J_gen : Ideal Q_R := Ideal.span (Set.range G) ⊔ Ideal.span {G'}
  have hI_Q_eq : I_Q = J_gen := by
    refine ideal_eq_of_map_quotient_eq (t := algebraMap R Q_R PowerSeries.X) ht_mem_M
      (K := J_gen) (J := I_Q) ?_ ?_ ?_
    · refine sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
        Ideal.mem_map_of_mem _ (hG_mem i)))
        ((Ideal.span_singleton_le_iff_mem I_Q).2 (Ideal.mem_map_of_mem _ hG'_mem))
    · have _ : Module.Flat R B_loc := Module.Flat.trans R B₀ B_loc
      have hreg_Bloc : IsSMulRegular B_loc (PowerSeries.X : R) :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
      intro x y hxy
      apply e_loc.injective
      apply hreg_Bloc
      dsimp only
      have h1 : ∀ z : Q_R ⧸ I_Q,
          (PowerSeries.X : R) • e_loc z =
            e_loc (Ideal.Quotient.mk I_Q (algebraMap R Q_R PowerSeries.X) * z) := fun z => by
        rw [Algebra.smul_def, map_mul, ← e_loc.commutes PowerSeries.X]
        rfl
      rw [h1 x, h1 y]
      exact congrArg e_loc hxy
    · have hmod_π : J_gen.map π_Q = I_Q.map π_Q := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, ← Set.range_comp]
        have hG_img : π_Q ∘ G = algebraMap P₀ Q₀ ∘ g := funext fun i => by
          change π_Q (algebraMap P_R Q_R (G_poly i)) = algebraMap P₀ Q₀ (g i)
          rw [Localization.localRingHom_to_map, hG_red i]
        have hG'_img : π_Q G' = algebraMap P₀ Q₀ g' := by
          change π_Q (algebraMap P_R Q_R G'_poly) = algebraMap P₀ Q₀ g'
          rw [Localization.localRingHom_to_map, hG'_red]
        have hI_Q_img : I_Q.map π_Q = I₀.map (algebraMap P₀ Q₀) := by
          dsimp only [I_Q]
          rw [Ideal.map_map]
          have hcomp : π_Q.comp (algebraMap P_R Q_R) = (algebraMap P₀ Q₀).comp π_c := by
            apply RingHom.ext; intro p; exact Localization.localRingHom_to_map M m π_c rfl p
          rw [hcomp, ← Ideal.map_map, hI_R_map_πc]
        rw [hG_img, hG'_img, hI_Q_img, hI₀_loc]
      let e_q : (Q_R ⧸ Ideal.span {algebraMap R Q_R PowerSeries.X}) ≃+* Q₀ :=
        (Ideal.quotEquivOfEq hker_πQ.symm).trans
          (RingHom.quotientKerEquivOfSurjective hπQ_surj)
      have he_q_inv : e_q.symm.toRingHom.comp π_Q =
          Ideal.Quotient.mk (Ideal.span {algebraMap R Q_R PowerSeries.X}) := by
        apply RingHom.ext; intro z
        apply e_q.injective
        change e_q (e_q.symm (π_Q z)) = π_Q z
        exact e_q.apply_symm_apply _
      rw [← he_q_inv, ← Ideal.map_map, ← Ideal.map_map, hmod_π]
  -- Lift the basis of `Ω[Q₀⁄k]` to a basis `b_QR` of `Ω[Q_R⁄R]` on `(G, Y)`.
  let b_R : Module.Basis (Fin r) Q_R Ω[Q_R⁄R] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale R P_R Q_R).basis
      (KaehlerDifferential.mvPolynomialBasis R (Fin r))
  have hb_R : ∀ i : Fin r, b_R i =
      D R Q_R (algebraMap P_R Q_R
        (MvPolynomial.X i - MvPolynomial.C (PowerSeries.C (c_coord i)))) := by
    intro i
    rw [map_sub, map_sub, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R P_R Q_R,
      Derivation.map_algebraMap, sub_zero]
    simp only [b_R, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply]
    exact KaehlerDifferential.map_D R R P_R Q_R (MvPolynomial.X i)
  let _ : Algebra R k := PowerSeries.constantCoeff.toAlgebra
  let π_Q_alg : Q_R →ₐ[R] Q₀ :=
    { π_Q with
      commutes' := fun f => by
        change π_Q (algebraMap R Q_R f) = algebraMap R Q₀ f
        rw [IsScalarTower.algebraMap_apply R P_R Q_R, Localization.localRingHom_to_map,
          MvPolynomial.algebraMap_eq]
        change algebraMap P₀ Q₀ (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C f)) =
          algebraMap k Q₀ (PowerSeries.constantCoeff f)
        rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] }
  have _ : IsLocalHom (π_Q_alg : Q_R →+* Q₀) := Localization.isLocalHom_localRingHom M m π_c rfl
  have hπQ_GY : ∀ s, π_Q_alg (Sum.elim G Y s) = Sum.elim (algebraMap P₀ Q₀ ∘ g) y s := fun s => by
    rcases s with i | j
    · change π_Q (algebraMap P_R Q_R (G_poly i)) = algebraMap P₀ Q₀ (g i)
      rw [Localization.localRingHom_to_map, hG_red i]
    · exact hπQ_ιQ_apply (y j)
  obtain ⟨b_QR, hb_QR⟩ := exists_basis_of_lifts_local hr π_Q_alg hπQ_surj b_R hb_R b₀
    (fun i => by
      rw [hb₀ i]; congr 1; symm
      change π_Q (algebraMap P_R Q_R (MvPolynomial.X i -
          MvPolynomial.C (PowerSeries.C (c_coord i)))) =
        algebraMap P₀ Q₀ (MvPolynomial.X i - MvPolynomial.C (c_coord i))
      rw [Localization.localRingHom_to_map, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
        PowerSeries.constantCoeff_C, map_sub])
    (by
      have heq : (fun (s : Fin (r - 2) ⊕ Fin 2) (l : Fin r) =>
          residue Q₀ ((b₀.coord l).compDer (D k Q₀) (π_Q_alg (Sum.elim G Y s)))) =
        (fun s l => residue Q₀ ((b₀.coord l).compDer (D k Q₀)
          (Sum.elim (algebraMap P₀ Q₀ ∘ g) y s))) := by
        ext s l; rw [hπQ_GY s]
      rw [heq]; exact hli_gy)
  -- Apply `algebraMap_mem_fittingIdeal_of_lifts_local`.
  let Jg_R : Ideal Q_R := Ideal.span (Set.range G)
  let W_R := Q_R ⧸ Jg_R
  have hGm : ∀ i, G i ∈ maximalIdeal Q_R := fun i => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
    exact Ideal.mem_map_of_mem _ (hI_R_le_M (hG_mem i))
  have _ : Module.Finite (Q_R ⧸ J_gen) Ω[(Q_R ⧸ J_gen)⁄R] :=
    moduleFinite_kaehlerDifferential_quotient b_R J_gen
  let q_W : W_R := Ideal.Quotient.mk Jg_R (ι_Q (algebraMap P₀ Q₀ g'))
  let u_W : W_R := Ideal.Quotient.mk Jg_R (algebraMap P_R Q_R H_poly)
  have hu_W : IsUnit u_W :=
    (IsLocalization.map_units Q_R (⟨H_poly, hH_notM⟩ : M.primeCompl)).map (Ideal.Quotient.mk Jg_R)
  have hq_W : q_W ∈ Ideal.span (Set.range (Ideal.Quotient.mk Jg_R ∘ Y)) ^ 2 := by
    have hmap_sq := Ideal.mem_map_of_mem ((Ideal.Quotient.mk Jg_R).comp ι_Q) hg'_sq
    rwa [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at hmap_sq
  have hG'_W : Ideal.Quotient.mk Jg_R G' =
      q_W + algebraMap R W_R PowerSeries.X * u_W := by
    change Ideal.Quotient.mk Jg_R (algebraMap P_R Q_R G'_poly) =
      Ideal.Quotient.mk Jg_R (ι_Q (algebraMap P₀ Q₀ g')) +
      Ideal.Quotient.mk Jg_R (algebraMap R Q_R PowerSeries.X) *
      Ideal.Quotient.mk Jg_R (algebraMap P_R Q_R H_poly)
    rw [← map_mul, ← map_add]
    congr 1
    rw [hG'_decomp, map_add, map_mul, IsScalarTower.algebraMap_apply R P_R Q_R,
      MvPolynomial.algebraMap_eq]
    congr 1
    exact (Localization.localRingHom_to_map m M ι_C hM_comap.symm g').symm
  have hfit_Jgen : algebraMap R (Q_R ⧸ J_gen) PowerSeries.X ∈
      fittingIdeal (Q_R ⧸ J_gen) Ω[(Q_R ⧸ J_gen)⁄R] 1 :=
    algebraMap_mem_fittingIdeal_of_lifts_local π_Q hπQ_surj hker_πQ
      (fun f => by
        rw [IsScalarTower.algebraMap_apply R P_R Q_R, Localization.localRingHom_to_map,
          MvPolynomial.algebraMap_eq]
        change algebraMap P₀ Q₀ (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C f)) =
          algebraMap k Q₀ (PowerSeries.constantCoeff f)
        rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply])
      ht_mem_M
      (fun i => by
        change π_Q (algebraMap P_R Q_R (G_poly i)) = algebraMap P₀ Q₀ (g i)
        rw [Localization.localRingHom_to_map, hG_red i])
      hGm
      (by
        change π_Q (algebraMap P_R Q_R G'_poly) = algebraMap P₀ Q₀ g'
        rw [Localization.localRingHom_to_map, hG'_red])
      (fun j => hπQ_ιQ_apply (y j))
      b_QR hb_QR hu_W hq_W hG'_W bW₀ hmW₀ hbW₀ hjac₀
  -- Transport from `Q_R ⧸ J_gen` to `B_loc`, then clear `s ∉ M_B`.
  have _ : Module.Finite B₀ Ω[B₀⁄R] :=
    moduleFinite_kaehlerDifferential_quotient (KaehlerDifferential.mvPolynomialBasis R (Fin r)) I_R
  exact exists_notMem_mul_X_mem_fittingIdeal_of_local_equiv M_B
    ((Ideal.quotientEquivAlgOfEq R hI_Q_eq.symm).trans e_loc) hfit_Jgen

/-- **Nodal Fitting ideal criterion on chart 0**: if `m ≥ I₀` is a singular maximal ideal of chart 0
on which the first-order deformation `ξ₀` does not vanish on some local quadratic equation `g''` in
`I₀ ∩ 𝔪_{Q₀}²`, then on the chart-0 deformation ring `B₀ = k⟦t⟧[Y] / I_R`, there exists `s ∉ M_B`
such that `s * t ∈ Fitt₁(Ω[B₀⁄k⟦t⟧])`. -/
theorem exists_notMem_mul_X_mem_fittingIdeal_at_node [IsAlgClosed k]
    {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁)
    (hrec₀ : ((formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 0)).map
      (powerSeriesChartProj k r 0) = L.ideal₀ 0)
    (hrec₁ : ((formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 0)).map
      (powerSeriesChartProj k r 1) = L.ideal₀ 1)
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    (a : MvPolynomial (Fin r) k ⧸ I₀) (ha : a ∉ m.map (Ideal.Quotient.mk I₀))
    [hSyn : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)]
    [hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀) Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1)]
    (hfit : let mB := m.map (Ideal.Quotient.mk I₀)
      have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      fittingIdeal (Localization.AtPrime mB) Ω[(Localization.AtPrime mB)⁄k] 1 ≠ ⊤)
    (hsm : ∃ (g'' : MvPolynomial (Fin r) k) (hg'' : g'' ∈ I₀),
      algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'' ∈
        maximalIdeal (Localization.AtPrime m) ^ 2 ∧
      ξ₀ (I₀.toCotangent ⟨g'', hg''⟩) ∉ m.map (Ideal.Quotient.mk I₀)) :
    let R := PowerSeries k
    let I_R := (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 0)
    let B₀ := MvPolynomial (Fin r) R ⧸ I_R
    let M_B : Ideal B₀ :=
      (m.comap (MvPolynomial.map PowerSeries.constantCoeff)).map (Ideal.Quotient.mk I_R)
    ∃ s : B₀, s ∉ M_B ∧
      s * algebraMap R B₀ PowerSeries.X ∈ fittingIdeal B₀ Ω[B₀⁄R] 1 := by
  classical
  let R := PowerSeries k
  let P₀ := MvPolynomial (Fin r) k
  let P_R := MvPolynomial (Fin r) R
  let I_R : Ideal P_R := (formalHomogIdeal L).toIdeal.map (TauCeti.dehomogenize 0)
  let Q₀ := Localization.AtPrime m
  let π_c : P_R →+* P₀ := MvPolynomial.map PowerSeries.constantCoeff
  let ι_C : P₀ →+* P_R := MvPolynomial.map PowerSeries.C
  have hπc_ιC : π_c.comp ι_C = RingHom.id P₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change π_c (ι_C (MvPolynomial.C c)) = MvPolynomial.C c
      dsimp only [π_c, ι_C]
      rw [MvPolynomial.map_C, MvPolynomial.map_C, PowerSeries.constantCoeff_C]
    · intro a
      change π_c (ι_C (MvPolynomial.X a)) = MvPolynomial.X a
      dsimp only [π_c, ι_C]
      rw [MvPolynomial.map_X, MvPolynomial.map_X]
  have hπc_ιC_apply : ∀ p : P₀, π_c (ι_C p) = p := fun p => by
    simpa only [RingHom.comp_apply, RingHom.id_apply] using RingHom.congr_fun hπc_ιC p
  have hπc_surj : Function.Surjective π_c := fun p => ⟨ι_C p, hπc_ιC_apply p⟩
  let M : Ideal P_R := m.comap π_c
  -- Step 1: Extract the special-fiber local LCI nodal presentation `(g, g', y)`.
  obtain ⟨g, g', y, hg_mem, hg'_mem, hmQ₀, hg'_sq, hI₀_loc, _, hW₀loc, bW₀, hmW₀, hbW₀, hjac₀⟩ :=
    local_lci_node_of_fittingIdeal_ne_top hr I₀ m hIm a ha hfit
  obtain ⟨c_coord, b₀, _, hmQ₀_coord, hb₀, _⟩ := mvPolynomial_maximal_coordinates m
  -- Step 2: Deduce `ξ₀ (I₀.toCotangent ⟨g', hg'_mem⟩) ∉ m.map mk` from `hsm`.
  let mB := m.map (Ideal.Quotient.mk I₀)
  have hmB_prime : mB.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hli_gy :
      LinearIndependent (ResidueField Q₀)
        (fun (s : Fin (r - 2) ⊕ Fin 2) (l : Fin r) =>
          residue Q₀ ((b₀.coord l).compDer (D k Q₀)
            (Sum.elim (algebraMap P₀ Q₀ ∘ g) y s))) := by
    let δ : Fin r → Derivation k Q₀ Q₀ := fun l => (b₀.coord l).compDer (D k Q₀)
    have hD : ∀ i j : Fin r,
        δ i (algebraMap P₀ Q₀ (MvPolynomial.X j - MvPolynomial.C (c_coord j))) =
        if i = j then 1 else 0 := fun i j => by
      change b₀.coord i (D k Q₀
        (algebraMap P₀ Q₀ (MvPolynomial.X j - MvPolynomial.C (c_coord j)))) = _
      rw [← hb₀ j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hwx : ∀ s : Fin (r - 2) ⊕ Fin 2,
        Sum.elim (algebraMap P₀ Q₀ ∘ g) y s ∈ maximalIdeal Q₀ := by
      rw [hmQ₀]
      exact Sum.forall.2 ⟨fun i => Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩),
        fun j => Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)⟩
    have hspan := TauCeti.span_residue_apply_eq_top_of_le_span_sup_sq
      (fun i => hmQ₀_coord ▸ Ideal.subset_span ⟨i, rfl⟩) hD hwx (by
        rw [Set.Sum.elim_range, Ideal.span_union, ← hmQ₀]
        exact le_sup_left)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]; omega)
  have hξ₀_g' : ξ₀ (I₀.toCotangent ⟨g', hg'_mem⟩) ∉ mB := by
    obtain ⟨g'', hg''_mem, hg''_sq, hξ''⟩ := hsm
    have hg''_in : algebraMap P₀ Q₀ g'' ∈
        Ideal.span (Set.range (algebraMap P₀ Q₀ ∘ g)) ⊔ Ideal.span {algebraMap P₀ Q₀ g'} := by
      rw [← hI₀_loc]
      exact Ideal.mem_map_of_mem _ hg''_mem
    rw [Submodule.mem_sup] at hg''_in
    obtain ⟨u_g, hu_g, u_g', hu_g', hu_add⟩ := hg''_in
    rw [Ideal.mem_span_range_iff_exists_fun] at hu_g
    obtain ⟨aQ, haQ⟩ := hu_g
    rw [Ideal.mem_span_singleton] at hu_g'
    obtain ⟨cQ, hcQ⟩ := hu_g'
    have hlin_Q : ∑ i, aQ i * algebraMap P₀ Q₀ (g i) ∈ maximalIdeal Q₀ ^ 2 := by
      have h1 : ∑ i, aQ i * algebraMap P₀ Q₀ (g i) =
          algebraMap P₀ Q₀ g'' - cQ * algebraMap P₀ Q₀ g' := by
        change ∑ i, aQ i * (algebraMap P₀ Q₀ ∘ g) i = _
        rw [haQ, ← hu_add, hcQ]; ring
      rw [h1]
      refine Ideal.sub_mem _ hg''_sq (Ideal.mul_mem_left _ cQ ?_)
      have hy_le : Ideal.span (Set.range y) ≤ maximalIdeal Q₀ := by
        rw [hmQ₀]; exact le_sup_right
      exact (by rw [sq, sq]; exact Ideal.mul_mono hy_le hy_le :
        Ideal.span (Set.range y) ^ 2 ≤ maximalIdeal Q₀ ^ 2) hg'_sq
    have haQ_mem : ∀ i : Fin (r - 2), aQ i ∈ maximalIdeal Q₀ := by
      have hgrad0 : (fun l : Fin r =>
          residue Q₀ ((b₀.coord l).compDer (D k Q₀)
            (∑ i, aQ i * algebraMap P₀ Q₀ (g i)))) = 0 :=
        TauCeti.residue_apply_eq_zero_of_mem_sq hlin_Q
      have hgm : ∀ i : Fin (r - 2), algebraMap P₀ Q₀ (g i) ∈ maximalIdeal Q₀ := fun i => by
        rw [hmQ₀]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
      rw [TauCeti.residue_apply_sum_mul aQ hgm] at hgrad0
      have hli_sub := hli_gy.comp Sum.inl Sum.inl_injective
      intro i
      exact (IsLocalRing.residue_eq_zero_iff _).1
        (Fintype.linearIndependent_iff.1 hli_sub (fun j => residue Q₀ (aQ j)) hgrad0 i)
    choose pA hA_eq using fun i => IsLocalization.mk'_surjective m.primeCompl (aQ i)
    let numA : Fin (r - 2) → P₀ := fun i => (pA i).1
    let denA : Fin (r - 2) → m.primeCompl := fun i => (pA i).2
    obtain ⟨⟨numC, ⟨denC, hdenC⟩⟩, hC_eq⟩ := IsLocalization.mk'_surjective m.primeCompl cQ
    have hC_eq' : IsLocalization.mk' Q₀ numC ⟨denC, hdenC⟩ = cQ := hC_eq
    let s₀ : P₀ := denC * ∏ i : Fin (r - 2), (denA i : P₀)
    have hs₀_not : s₀ ∉ m :=
      m.primeCompl.mul_mem hdenC (m.primeCompl.prod_mem fun i _ => (denA i).2)
    let A_poly : Fin (r - 2) → P₀ := fun i =>
      denC * (∏ j ∈ Finset.univ.erase i, (denA j : P₀)) * numA i
    let C_poly : P₀ := (∏ i : Fin (r - 2), (denA i : P₀)) * numC
    have hpoly_eq : s₀ * g'' = ∑ i, A_poly i * g i + C_poly * g' := by
      apply IsLocalization.injective Q₀ (M := m.primeCompl) (le_nonZeroDivisors_of_noZeroDivisors
        (fun h0 => h0 m.zero_mem))
      rw [map_mul, map_add, map_sum, map_mul]
      rw [← hu_add, ← haQ, hcQ, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ← hA_eq i, ← mul_assoc]
        congr 1
        dsimp only [s₀, A_poly]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (denA j : P₀)) (Finset.mem_univ i)]
        simp only [map_mul]
        have hmul : algebraMap P₀ Q₀ (denA i : P₀) * IsLocalization.mk' Q₀ (pA i).1 (pA i).2 =
            algebraMap P₀ Q₀ (numA i) :=
          IsLocalization.mk'_spec' Q₀ (pA i).1 (pA i).2
        calc algebraMap P₀ Q₀ denC *
              (algebraMap P₀ Q₀ (denA i : P₀) *
                algebraMap P₀ Q₀ (∏ j ∈ Finset.univ.erase i, (denA j : P₀))) *
              IsLocalization.mk' Q₀ (pA i).1 (pA i).2
            = algebraMap P₀ Q₀ denC *
                algebraMap P₀ Q₀ (∏ j ∈ Finset.univ.erase i, (denA j : P₀)) *
                (algebraMap P₀ Q₀ (denA i : P₀) * IsLocalization.mk' Q₀ (pA i).1 (pA i).2) := by
              ring
          _ = algebraMap P₀ Q₀ denC *
                algebraMap P₀ Q₀ (∏ j ∈ Finset.univ.erase i, (denA j : P₀)) *
                algebraMap P₀ Q₀ (numA i) := by rw [hmul]
      · dsimp only [s₀, C_poly]
        rw [← hC_eq', map_mul, map_mul]
        have hmulC : algebraMap P₀ Q₀ denC * IsLocalization.mk' Q₀ numC ⟨denC, hdenC⟩ =
            algebraMap P₀ Q₀ numC :=
          IsLocalization.mk'_spec' Q₀ numC ⟨denC, hdenC⟩
        calc algebraMap P₀ Q₀ denC * algebraMap P₀ Q₀ (∏ i, (denA i : P₀)) *
              (algebraMap P₀ Q₀ g' * IsLocalization.mk' Q₀ numC ⟨denC, hdenC⟩)
            = algebraMap P₀ Q₀ (∏ i, (denA i : P₀)) *
                (algebraMap P₀ Q₀ denC * IsLocalization.mk' Q₀ numC ⟨denC, hdenC⟩) *
                algebraMap P₀ Q₀ g' := by ring
          _ = algebraMap P₀ Q₀ (∏ i, (denA i : P₀)) * algebraMap P₀ Q₀ numC *
                algebraMap P₀ Q₀ g' := by rw [hmulC]
    have hA_mem : ∀ i, A_poly i ∈ m := fun i => by
      have hnum : algebraMap P₀ Q₀ (numA i) ∈ maximalIdeal Q₀ := by
        have h1 : algebraMap P₀ Q₀ (numA i) = algebraMap P₀ Q₀ (denA i : P₀) * aQ i := by
          rw [← hA_eq i]; exact (IsLocalization.mk'_spec' Q₀ (pA i).1 (pA i).2).symm
        rw [h1]; exact Ideal.mul_mem_left _ _ (haQ_mem i)
      have hnum_m : numA i ∈ m := by
        by_contra hnot
        exact (IsLocalRing.notMem_maximalIdeal.mpr
          (IsLocalization.map_units Q₀ (⟨numA i, hnot⟩ : m.primeCompl))) hnum
      exact Ideal.mul_mem_left _ _ hnum_m
    have hcot_eq :
        Ideal.Quotient.mk I₀ s₀ • I₀.toCotangent ⟨g'', hg''_mem⟩ =
          ∑ i, Ideal.Quotient.mk I₀ (A_poly i) • I₀.toCotangent ⟨g i, hg_mem i⟩ +
            Ideal.Quotient.mk I₀ C_poly • I₀.toCotangent ⟨g', hg'_mem⟩ := by
      have hsmul : ∀ (c p : P₀) (hp : p ∈ I₀),
          Ideal.Quotient.mk I₀ c • I₀.toCotangent ⟨p, hp⟩ =
            I₀.toCotangent ⟨c * p, Ideal.mul_mem_left I₀ c hp⟩ := fun c p hp => rfl
      rw [hsmul, hsmul]
      simp_rw [hsmul]
      rw [← map_sum, ← map_add]
      congr 1; apply Subtype.ext
      simpa using hpoly_eq
    have hξ_eq := congrArg ξ₀ hcot_eq
    simp only [map_smul, map_add, map_sum, smul_eq_mul] at hξ_eq
    intro hg'_in
    have hrhs_in : ∑ i, Ideal.Quotient.mk I₀ (A_poly i) * ξ₀ (I₀.toCotangent ⟨g i, hg_mem i⟩) +
        Ideal.Quotient.mk I₀ C_poly * ξ₀ (I₀.toCotangent ⟨g', hg'_mem⟩) ∈ mB :=
      Ideal.add_mem _ (Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hA_mem i)))
        (Ideal.mul_mem_left _ _ hg'_in)
    rw [← hξ_eq] at hrhs_in
    rcases hmB_prime.mem_or_mem hrhs_in with hs_in | hξ_in
    · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs_in
      obtain ⟨w, hw, hw_eq⟩ := hs_in
      have hdiff : s₀ - w ∈ I₀ := Ideal.Quotient.eq.mp hw_eq.symm
      exact hs₀_not (by simpa using Ideal.add_mem m (hIm hdiff) hw)
    · exact hξ'' hξ_in
  -- Step 3: Lift `g, g'` to `G_poly, G'_poly ∈ I_R` and verify `H_poly ∉ M` via `firstOrderLift`.
  have hI_R_map_πc : I_R.map π_c = I₀ := by
    have hcomp : π_c = (polyArtinZeroEquiv k r).toRingHom.comp (powerSeriesChartProj k r 0) := by
      apply MvPolynomial.ringHom_ext
      · intro f
        apply (polyArtinZeroEquiv k r).symm.injective
        change (polyArtinZeroEquiv k r).symm
            (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C f)) =
          (polyArtinZeroEquiv k r).symm ((polyArtinZeroEquiv k r)
            (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
              (MvPolynomial.C f)))
        rw [AlgEquiv.symm_apply_apply, MvPolynomial.map_C, MvPolynomial.map_C,
          polyArtinZeroEquiv_symm_C]
        congr 1
        apply (artinZeroEquiv k).injective
        rw [AlgEquiv.apply_symm_apply]; rfl
      · intro a
        apply (polyArtinZeroEquiv k r).symm.injective
        change (polyArtinZeroEquiv k r).symm
            (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.X a)) =
          (polyArtinZeroEquiv k r).symm ((polyArtinZeroEquiv k r)
            (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
              (MvPolynomial.X a)))
        rw [AlgEquiv.symm_apply_apply, MvPolynomial.map_X, MvPolynomial.map_X,
          polyArtinZeroEquiv_symm_X]
    rw [hcomp, ← Ideal.map_map, hrec₀, L.base₀]
  have hlift_I : ∀ p ∈ I₀, ∃ F ∈ I_R, π_c F = p := fun p hp => by
    rwa [← hI_R_map_πc, Ideal.mem_map_iff_of_surjective π_c hπc_surj] at hp
  choose G_poly hG_mem hG_red using fun i => hlift_I (g i) (hg_mem i)
  obtain ⟨G'_poly, hG'_mem, hG'_red⟩ := hlift_I g' hg'_mem
  have hdiff_red : π_c (G'_poly - ι_C g') = 0 := by
    rw [map_sub, hG'_red, hπc_ιC_apply g', sub_self]
  obtain ⟨H_poly, hH_eq⟩ := exists_C_X_mul_of_map_constantCoeff_eq_zero _ hdiff_red
  have hG'_decomp : G'_poly = ι_C g' + MvPolynomial.C PowerSeries.X * H_poly :=
    eq_add_of_sub_eq' hH_eq
  have hH_notM : H_poly ∉ M := by
    have hmem1 : powerSeriesChartProj k r 1 G'_poly ∈ firstOrderLift I₀ ξ₀ := by
      rw [← L.first₀, ← hrec₁]; exact Ideal.mem_map_of_mem _ hG'_mem
    have hproj1_eq : powerSeriesChartProj k r 1 G'_poly =
        polyLiftBase k r 1 g' + polyMulTop k r 0 (π_c H_poly) := by
      rw [hG'_decomp, map_add, map_mul]
      congr 1
      · change MvPolynomial.map
            (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}))
            (MvPolynomial.map PowerSeries.C g') = polyLiftBase k r 1 g'
        rw [MvPolynomial.map_map]; rfl
      · rw [polyMulTop_def, pow_one]
        change MvPolynomial.map
            (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}))
            (MvPolynomial.C PowerSeries.X) *
          powerSeriesChartProj k r 1 H_poly =
            MvPolynomial.C (artinT k 1) * polyLiftBase k r 1 (π_c H_poly)
        rw [MvPolynomial.map_C]
        have hdiff_H : ∃ z, powerSeriesChartProj k r 1 H_poly - polyLiftBase k r 1 (π_c H_poly) =
            MvPolynomial.C (artinT k 1) * z := by
          have h0 : polyArtinProj k r 0
              (powerSeriesChartProj k r 1 H_poly - polyLiftBase k r 1 (π_c H_poly)) = 0 := by
            rw [map_sub, polyArtinProj_comp_powerSeriesChartProj, polyArtinProj_polyLiftBase]
            apply (polyArtinZeroEquiv k r).injective
            rw [map_zero, map_sub]
            have h0_eq :
                polyArtinZeroEquiv k r (powerSeriesChartProj k r 0 H_poly) = π_c H_poly := by
              change MvPolynomial.map (artinZeroEquiv k).toRingHom (MvPolynomial.map
                (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1})) H_poly) =
                MvPolynomial.map PowerSeries.constantCoeff H_poly
              rw [MvPolynomial.map_map]; rfl
            rw [h0_eq, sub_eq_zero]
            exact (polyToBase_polyLiftBase k r 0 (π_c H_poly)).symm
          obtain ⟨w, hw⟩ := ((polyArtinStep k r 0).proj_eq_zero_iff _).mp h0
          exact ⟨polyLiftBase k r 1 w, by simpa [polyMulTop_def, pow_one] using hw⟩
        have hkill : MvPolynomial.C (artinT k 1) *
            (powerSeriesChartProj k r 1 H_poly - polyLiftBase k r 1 (π_c H_poly)) = 0 := by
          obtain ⟨z, hz⟩ := hdiff_H
          rw [hz, ← mul_assoc, ← map_mul, ← pow_two, artinT_pow_succ_eq_zero, map_zero, zero_mul]
        change MvPolynomial.C (artinT k 1) * _ = _
        exact sub_eq_zero.mp (by rw [← mul_sub]; exact hkill)
    rw [hproj1_eq] at hmem1
    have hcoeff := firstOrderLift_coeff_eq ξ₀ hg'_mem hmem1
    intro hHM
    have hmem_mB : Ideal.Quotient.mk I₀ (π_c H_poly) ∈ mB := Ideal.mem_map_of_mem _ hHM
    rw [hcoeff, Ideal.neg_mem_iff] at hmem_mB
    exact hξ₀_g' hmem_mB
  exact exists_notMem_mul_X_mem_fittingIdeal_of_lifts hr hI_R_map_πc
    (moduleFlat_dehomogenize_formalHomogIdeal L 0) m hIm hg'_sq hI₀_loc hW₀loc bW₀ hmW₀ hbW₀
    hjac₀ b₀ hb₀ hli_gy hG_mem hG_red hG'_mem hG'_red hG'_decomp hH_notM

end NodeFittingIdeal

/-! ### Section 4: Smoothness of the Generic Fiber -/

section GenericSmoothness

variable {k : Type u} [Field k]

/-- On the `j`-th standard affine chart `U_j ≅ Spec B_j` of `𝒳 = Proj J.quotientGrading`, if `x`
lies in the relative singular locus of `𝒳` over `Spec R`, then `Fitt₁(Ω[B_j⁄R])` is contained in
the prime ideal corresponding to `x`. -/
private lemma fittingIdeal_le_of_mem_singularLocus_projChart
    (R : Type u) [CommRing R] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    [Flat (Proj J.quotientGrading ↘ Spec (.of R))]
    [LocallyOfFinitePresentation (Proj J.quotientGrading ↘ Spec (.of R))]
    [PureRelativeDimension 1 (Proj J.quotientGrading ↘ Spec (.of R))]
    (j : Fin (r + 1)) {x : Proj J.quotientGrading}
    (hx_U : x ∈ Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)))
    (hx_sing : x ∈ ((Proj J.quotientGrading).singularLocus R).support) :
    let B := MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize (R := R) j)
    fittingIdeal B Ω[B⁄R] 1 ≤ ((projChartIsoSpec J j).hom ⟨x, hx_U⟩).asIdeal := by
  classical
  intro B
  let 𝒳 := Proj J.quotientGrading
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let U : 𝒳.Opens :=
    Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
  let e : U.toScheme ≅ Spec (.of B) := projChartIsoSpec J j
  have he_over : e.inv ≫ U.ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    projChartIsoSpec_hom_over J j
  have hU_aff : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading j) one_pos
  let _ : Algebra R Γ(𝒳, U) :=
    ((𝒳.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have _ := finiteType_sections_of_locallyOfFiniteType R 𝒳 ⟨U, hU_aff⟩
  have hsing_U := 𝒳.singularLocus_ideal (R := R) ⟨U, hU_aff⟩
  have hx_mem_zero : x ∈ 𝒳.zeroLocus (U := U)
      (fittingIdeal Γ(𝒳, U) Ω[Γ(𝒳, U)⁄R] 1 : Set Γ(𝒳, U)) := by
    have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := 𝒳.singularLocus R) (U := ⟨U, hU_aff⟩) hx_U).mp hx_sing
    rwa [hsing_U] at h1
  let eB : B ≃ₐ[R] Γ(𝒳, U) :=
    AlgEquiv.ofRingEquiv (f := projChartRingEquiv J j) fun a => by
      change projChartRingEquiv J j (algebraMap R B a) =
        ((𝒳.baseRingToStructurePresheaf R).app (op U)).hom a
      have hcomp :
          (e.inv ≫ U.ι ≫ π).appTop = π.appTop ≫ U.ι.appTop ≫ e.inv.appTop := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
      have h4 := ConcreteCategory.congr_hom (congrArg (fun f : Spec (.of B) ⟶ Spec (.of R) =>
        (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ e.hom.appTop ≫ U.topIso.hom) he_over) a
      have h5 : (Spec.map (CommRingCat.ofHom (algebraMap R B))).appTop =
          (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom (algebraMap R B) ≫
            (Scheme.ΓSpecIso (.of B)).inv := by
        rw [← Iso.inv_comp_eq]
        exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R B))).symm
      rw [hcomp, h5] at h4
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at h4
      have hcancel : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]; simp
      rw [← Category.assoc e.inv.appTop, hcancel, Category.id_comp] at h4
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      have hU_app : U.ι.appTop ≫ U.topIso.hom = 𝒳.presheaf.map (homOfLE le_top).op := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        exact (𝒳.presheaf.map_comp _ _).symm
      rw [hU_app] at h4; exact h4.symm
  have hfit_eq : fittingIdeal Γ(𝒳, U) Ω[Γ(𝒳, U)⁄R] 1 =
      (fittingIdeal B Ω[B⁄R] 1).map eB :=
    fittingIdeal_kaehlerDifferential_eq_map_algEquiv eB 1
  have hpx_eq : e.hom ⟨x, hx_U⟩ =
      PrimeSpectrum.comap eB.toRingHom (hU_aff.primeIdealOf ⟨x, hx_U⟩) := by
    let φ_eB : CommRingCat.of B ⟶ Γ(𝒳, U) :=
      (Scheme.ΓSpecIso (.of B)).inv ≫ e.hom.appTop ≫ U.topIso.hom
    have hhom_eq : e.hom = U.toSpecΓ ≫ Spec.map φ_eB := by
      apply (ΓSpec.adjunction.homEquiv U.toScheme (.op (.of B))).symm.injective
      apply Quiver.Hom.unop_inj
      change (Scheme.ΓSpecIso (.of B)).inv ≫ e.hom.appTop =
        (Scheme.ΓSpecIso (.of B)).inv ≫ (U.toSpecΓ ≫ Spec.map φ_eB).appTop
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc]
      have htoSpec : (Scheme.ΓSpecIso Γ(𝒳, U)).inv ≫ U.toSpecΓ.appTop = U.topIso.inv := by
        rw [Scheme.Opens.toSpecΓ_appTop U, Iso.inv_hom_id_assoc]
      rw [htoSpec]
      dsimp only [φ_eB]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let xU : U.toScheme := ⟨x, hx_U⟩
    have happ := congrArg (fun f : U.toScheme ⟶ Spec (.of B) => f xU) hhom_eq
    refine happ.trans ?_
    change PrimeSpectrum.comap φ_eB.hom (U.toSpecΓ xU) =
      PrimeSpectrum.comap eB.toRingHom (hU_aff.isoSpec.hom xU)
    rw [IsAffineOpen.isoSpec_hom]; rfl
  have hq_le : fittingIdeal Γ(𝒳, U) Ω[Γ(𝒳, U)⁄R] 1 ≤
      (hU_aff.primeIdealOf ⟨x, hx_U⟩).asIdeal := by
    have hZ := congrArg (hU_aff.primeIdealOf ⟨x, hx_U⟩ ∈ ·)
      (hU_aff.fromSpec_preimage_zeroLocus
        (fittingIdeal Γ(𝒳, U) Ω[Γ(𝒳, U)⁄R] 1 : Set Γ(𝒳, U)))
    have hpre := (Set.mem_preimage (f := hU_aff.fromSpec) (a := hU_aff.primeIdealOf ⟨x, hx_U⟩)
      (s := 𝒳.zeroLocus (U := U) (fittingIdeal Γ(𝒳, U) Ω[Γ(𝒳, U)⁄R] 1 : Set Γ(𝒳, U)))).symm.trans
        (hZ.to_iff.trans (PrimeSpectrum.mem_zeroLocus _ _))
    rw [hU_aff.fromSpec_primeIdealOf ⟨x, hx_U⟩] at hpre
    exact hpre.mp hx_mem_zero
  rw [hpx_eq]
  change fittingIdeal B Ω[B⁄R] 1 ≤ (hU_aff.primeIdealOf ⟨x, hx_U⟩).asIdeal.comap eB
  rwa [← Ideal.map_le_iff_le_comap, ← hfit_eq]

/-- Given a maximal ideal `M₀` of `B₀ = k⟦t⟧[X]/I_R` containing `t` and `Fitt₁(Ω[B₀⁄k⟦t⟧])`,
its reduction mod `t` defines a maximal ideal `m` of `k[X]` containing `I₀ = π_c(I_R)` such that
`M₀ = (m.comap π_c).map mk` and `Fitt₁(Ω[(k[X]/I₀)⁄k]) ≤ m.map mk`. -/
private lemma exists_specialFiber_sing_of_maximal_projChart {r : ℕ}
    {I₀ : Ideal (MvPolynomial (Fin r) k)}
    {I_R : Ideal (MvPolynomial (Fin r) (PowerSeries k))}
    (hI_R_map_πc : I_R.map (MvPolynomial.map PowerSeries.constantCoeff) = I₀)
    (M₀ : Ideal (MvPolynomial (Fin r) (PowerSeries k) ⧸ I_R)) [M₀.IsMaximal]
    (ht_in_M₀ : algebraMap (PowerSeries k)
      (MvPolynomial (Fin r) (PowerSeries k) ⧸ I_R) PowerSeries.X ∈ M₀)
    (hfit_M₀ : fittingIdeal (MvPolynomial (Fin r) (PowerSeries k) ⧸ I_R)
      Ω[(MvPolynomial (Fin r) (PowerSeries k) ⧸ I_R)⁄PowerSeries k] 1 ≤ M₀) :
    ∃ (m : Ideal (MvPolynomial (Fin r) k)),
      m.IsMaximal ∧ I₀ ≤ m ∧
      M₀ = (m.comap (MvPolynomial.map PowerSeries.constantCoeff)).map (Ideal.Quotient.mk I_R) ∧
      fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀) Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1 ≤
        m.map (Ideal.Quotient.mk I₀) := by
  classical
  let R := PowerSeries k
  let B₀ := MvPolynomial (Fin r) R ⧸ I_R
  let A₀ := MvPolynomial (Fin r) k ⧸ I₀
  let _ : Algebra R k := PowerSeries.constantCoeff.toAlgebra
  let π_c : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) k :=
    MvPolynomial.map PowerSeries.constantCoeff
  have hπc_surj : Function.Surjective π_c := fun p => ⟨MvPolynomial.map PowerSeries.C p, by
    dsimp only [π_c]; rw [MvPolynomial.map_map]
    have : PowerSeries.constantCoeff.comp (PowerSeries.C (R := k)) = RingHom.id k := by
      ext c; simp
    rw [this, MvPolynomial.map_id]⟩
  let q_red : B₀ →+* A₀ :=
    Ideal.Quotient.lift I_R ((Ideal.Quotient.mk I₀).comp π_c) fun f hf => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hI_R_map_πc]
      exact Ideal.mem_map_of_mem π_c hf
  have hq_red_surj : Function.Surjective q_red := fun y => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf⟩ := hπc_surj p
    exact ⟨Ideal.Quotient.mk I_R f, by change Ideal.Quotient.mk I₀ (π_c f) = _; rw [hf]⟩
  have hker_q_red_le : RingHom.ker q_red ≤ M₀ := by
    intro b hb
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk I₀ (π_c f) = 0 at hb
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hI_R_map_πc,
      Ideal.mem_map_iff_of_surjective π_c hπc_surj] at hb
    obtain ⟨g, hg, hgf⟩ := hb
    have hdiff : π_c (f - g) = 0 := by rw [map_sub, hgf, sub_self]
    obtain ⟨h, hh⟩ := exists_C_X_mul_of_map_constantCoeff_eq_zero _ hdiff
    have hmk : Ideal.Quotient.mk I_R f =
        algebraMap R B₀ PowerSeries.X * Ideal.Quotient.mk I_R h := by
      have hfg : Ideal.Quotient.mk I_R f = Ideal.Quotient.mk I_R (f - g) := by
        rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hg, sub_zero]
      rw [hfg, hh, map_mul]; rfl
    rw [hmk]
    exact Ideal.mul_mem_right _ _ ht_in_M₀
  let mB₀ : Ideal A₀ := M₀.map q_red
  have hcomap_q : mB₀.comap q_red = M₀ := by
    rw [Ideal.comap_map_of_surjective q_red hq_red_surj M₀]
    exact sup_eq_left.mpr hker_q_red_le
  have hM₀_max : M₀.IsMaximal := inferInstance
  have _ : mB₀.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hM₀_max.ne_top (Ideal.eq_top_of_isUnit_mem M₀
        (hcomap_q ▸ show q_red 1 ∈ mB₀ by rwa [map_one]) isUnit_one),
      fun J b hJ hb_not hb_in => ?_⟩
    obtain ⟨a, rfl⟩ := hq_red_surj b
    have ha_not : a ∉ M₀ := fun ha => hb_not (Ideal.mem_map_of_mem q_red ha)
    have hlt : M₀ < J.comap q_red :=
      lt_of_le_of_ne (fun x hx => hJ (Ideal.mem_map_of_mem q_red hx))
        (fun heq => ha_not (heq ▸ hb_in))
    have h1 : (1 : B₀) ∈ J.comap q_red := (hM₀_max.out.2 _ hlt) ▸ trivial
    simpa only [Ideal.mem_comap, map_one] using h1
  let m : Ideal (MvPolynomial (Fin r) k) := mB₀.comap (Ideal.Quotient.mk I₀)
  have hm_max : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIm : I₀ ≤ m := fun p hp => by
    change Ideal.Quotient.mk I₀ p ∈ mB₀
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact mB₀.zero_mem
  have hm_map : m.map (Ideal.Quotient.mk I₀) = mB₀ :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective mB₀
  have hM₀_eq : M₀ = (m.comap π_c).map (Ideal.Quotient.mk I_R) := by
    ext b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    constructor
    · intro hf
      refine Ideal.mem_map_of_mem _ ?_
      change Ideal.Quotient.mk I₀ (π_c f) ∈ mB₀
      rw [← hcomap_q] at hf
      exact hf
    · intro hf
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hf
      obtain ⟨g, hg, hgf⟩ := hf
      rw [← hgf, ← hcomap_q]
      exact hg
  have hfit_mB₀ : fittingIdeal A₀ Ω[A₀⁄k] 1 ≤ mB₀ := by
    let _ : Algebra B₀ A₀ := q_red.toAlgebra
    have _ : IsScalarTower R B₀ A₀ := ⟨fun a b z => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      change Ideal.Quotient.mk I₀ (π_c (MvPolynomial.C a * f)) * Ideal.Quotient.mk I₀ p =
        Ideal.Quotient.mk I₀ (MvPolynomial.C (PowerSeries.constantCoeff a)) *
          (Ideal.Quotient.mk I₀ (π_c f) * Ideal.Quotient.mk I₀ p)
      rw [map_mul, MvPolynomial.map_C, map_mul, mul_assoc]⟩
    let eBC : (k ⊗[R] B₀) ≃ₐ[k] A₀ :=
      (mvPolyQuotBaseChangeEquiv k I_R).trans (Ideal.quotientEquivAlgOfEq k hI_R_map_πc)
    have _ : Algebra.IsPushout R k B₀ A₀ := by
      refine ⟨IsBaseChange.of_equiv eBC.toLinearEquiv fun b => ?_⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      change eBC (1 ⊗ₜ[R] Ideal.Quotient.mk I_R p) = q_red (Ideal.Quotient.mk I_R p)
      dsimp only [eBC]
      rw [AlgEquiv.trans_apply, mvPolyQuotBaseChangeEquiv_tmul, one_smul]
      rfl
    have hbc : IsBaseChange A₀ (KaehlerDifferential.map R k B₀ A₀) := by
      let eK := KaehlerDifferential.tensorKaehlerEquiv R k B₀ A₀
      have heq_map : (eK.toLinearMap.restrictScalars B₀).comp
          (TensorProduct.mk B₀ A₀ Ω[B₀⁄R] 1) = KaehlerDifferential.map R k B₀ A₀ := by
        apply Derivation.liftKaehlerDifferential_unique
        ext b
        change eK (1 ⊗ₜ[B₀] D R B₀ b) = KaehlerDifferential.map R k B₀ A₀ (D R B₀ b)
        rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul, KaehlerDifferential.map_D]
      rw [← heq_map]
      exact (TensorProduct.isBaseChange B₀ Ω[B₀⁄R] A₀).comp (IsBaseChange.ofEquiv eK)
    rw [hbc.fittingIdeal_eq_map 1]
    exact Ideal.map_mono hfit_M₀
  exact ⟨m, hm_max, hIm, hM₀_eq, hm_map ▸ hfit_mB₀⟩

/-- **Main Theorem of Pillar 4 (Generic-Fiber Smoothness)**:
Given a prestable curve `i : X ↪ ℙʳ_k` (`2 ≤ r`, `k = k̄`) positioned so `U₀ ⊔ U₁ = ⊤` and
`Sing(X/k) ⊆ U₀`, and a glued formal curve lift `L` whose chart-0 first-order section `ξ₀`
smooths every node of `X`, the algebraized deformation `π : Proj (formalHomogIdeal L) ⟶ Spec k⟦t⟧`
is syntomic of relative dimension `1`, and its generic fiber over `K = Frac(k⟦t⟧)` is smooth of
relative dimension `1`. -/
theorem smoothOfRelativeDimension_one_genericFiber [IsAlgClosed k]
    {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hsing_sub :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ((X.singularLocus k).support : Set X) ⊆
        (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) : Set X))
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁)
    (hsm : ∀ (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal],
      RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0) ≤ m →
      fittingIdeal (MvPolynomial (Fin r) k ⧸ RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
          ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
          ((projectiveSpaceUniversalFamily k r).pullback i).sections 0))
        Ω[(MvPolynomial (Fin r) k ⧸ RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
          ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
          ((projectiveSpaceUniversalFamily k r).pullback i).sections 0))⁄k] 1 ≤
        m.map (Ideal.Quotient.mk _) →
      ∃ (g'' : MvPolynomial (Fin r) k) (hg'' : g'' ∈ _),
        algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'' ∈
          maximalIdeal (Localization.AtPrime m) ^ 2 ∧
        ξ₀ ((RingHom.ker _).toCotangent ⟨g'', hg''⟩) ∉ m.map (Ideal.Quotient.mk _)) :
    let R := PowerSeries k
    let K := FractionRing R
    let J := formalHomogIdeal L
    let 𝒳 := Proj J.quotientGrading
    let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
    let J_K := baseChangeHomogIdeal K J
    SyntomicOfRelativeDimension 1 π ∧
    SmoothOfRelativeDimension 1 (Proj J_K.quotientGrading ↘ Spec (.of K)) ∧
    SmoothOfRelativeDimension 1 (genericFiber R K π).hom := by
  classical
  intro R K J 𝒳 π J_K
  have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic
  obtain ⟨hprop, hflat, hlfp, _, _, _, hrec, _, _⟩ := formalCurveAlgebraization i hcov L
  have hsyn_π : SyntomicOfRelativeDimension 1 π :=
    PaperLib.AlgebraicGeometry.BrillNoetherModuli.syntomicOfRelativeDimension_one_formalCurve
      i hcov L
  let _ : Algebra R k := PowerSeries.constantCoeff.toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  have hpb0 := isPullback_proj_baseChange k J
  have hpbK := isPullback_proj_baseChange K J
  have hsyn_K : SyntomicOfRelativeDimension 1 (Proj J_K.quotientGrading ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpbK hsyn_π
  have hsyn_0 : SyntomicOfRelativeDimension 1 (Proj J₀.quotientGrading ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback hpb0 hsyn_π
  -- Show `(Proj J_K.quotientGrading).singularLocus K = ⊤` by contradiction.
  have hsing_K_top : (Proj J_K.quotientGrading).singularLocus K = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, eq_bot_iff]
    intro xK hxK
    let qK : Proj J_K.quotientGrading ⟶ 𝒳 :=
      Proj.map (baseChangeQuotientGradedHom K J)
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
          (baseChangeQuotientGradedHom K J) (baseChangeQuotientGradedHom_algebraMap K J)
          (isBaseChange_baseChangeQuotientGradedHom K J))
    have hsing_pbK : (Proj J_K.quotientGrading).singularLocus K =
        (𝒳.singularLocus R).comap qK :=
      Scheme.singularLocus_eq_comap_of_isPullback hpbK
    let x : 𝒳 := qK xK
    have hx_sing : x ∈ (𝒳.singularLocus R).support := by
      rw [hsing_pbK, Scheme.IdealSheafData.support_comap] at hxK
      exact hxK
    -- `π x` is the generic point `⊥` of `Spec R`.
    have hπx : π x = ⟨⊥, Ideal.isPrime_bot⟩ := by
      have hcomm : (qK ≫ π) xK =
          ((Proj J_K.quotientGrading ↘ Spec (.of K)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R K))) xK :=
        congrArg (fun f : Proj J_K.quotientGrading ⟶ Spec (.of R) => f xK) hpbK.w
      change (qK ≫ π) xK = _
      rw [hcomm, Scheme.Hom.comp_apply]
      apply PrimeSpectrum.ext
      change ((Proj J_K.quotientGrading ↘ Spec (.of K)) xK).asIdeal.comap (algebraMap R K) = ⊥
      have _ : ((Proj J_K.quotientGrading ↘ Spec (.of K)) xK).asIdeal.IsPrime :=
        ((Proj J_K.quotientGrading ↘ Spec (.of K)) xK).isPrime
      have hbotK : ((Proj J_K.quotientGrading ↘ Spec (.of K)) xK).asIdeal = ⊥ :=
        Ideal.eq_bot_of_prime _
      rw [hbotK, ← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro a ha
      exact IsFractionRing.injective R K (ha.trans (map_zero _).symm)
    -- By properness of `π`, `closure {x}` meets the closed fiber in a singular point `x₀`.
    let Z : Set 𝒳 := closure {x}
    have hZ_sub : Z ⊆ ((𝒳.singularLocus R).support : Set 𝒳) :=
      closure_minimal (Set.singleton_subset_iff.mpr hx_sing)
        (𝒳.singularLocus R).support.isClosed
    have hπZ_cl : IsClosed (π '' Z) := π.isClosedMap Z isClosed_closure
    have hgen_in : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R)) ∈ π '' Z :=
      ⟨x, subset_closure (Set.mem_singleton x), hπx⟩
    let p_max : Spec (.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    have hp_max_in : p_max ∈ π '' Z := by
      have hspec : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R)) ⤳ p_max :=
        (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
      exact hspec.mem_closed hπZ_cl hgen_in
    obtain ⟨x₀, hx₀Z, hπx₀⟩ := hp_max_in
    have hx_spec : x ⤳ x₀ := specializes_iff_mem_closure.mpr hx₀Z
    -- Show `x₀` lies in chart 0 `U₀_𝒳` by lifting to `Proj J₀ ≅ X` and using `hsing_sub`.
    let U₀_𝒳 : 𝒳.Opens :=
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0))
    have hx₀_U₀ : x₀ ∈ U₀_𝒳 := by
      let z_k : Spec (.of k) := ⟨⊥, Ideal.isPrime_bot⟩
      have hπx₀_eq : π x₀ =
          (Spec.map (CommRingCat.ofHom (algebraMap R k))) z_k := by
        rw [hπx₀]
        apply PrimeSpectrum.ext
        change IsLocalRing.maximalIdeal R =
          (⊥ : Ideal k).comap (PowerSeries.constantCoeff (R := k))
        rw [← RingHom.ker_eq_comap_bot, PowerSeries.maximalIdeal_eq_span_X]
        ext f
        rw [Ideal.mem_span_singleton, RingHom.mem_ker, PowerSeries.X_dvd_iff]
      obtain ⟨w, hwx, _⟩ := Scheme.Pullback.exists_preimage_pullback x₀ z_k hπx₀_eq
      let q0 : Proj J₀.quotientGrading ⟶ 𝒳 :=
        Proj.map (baseChangeQuotientGradedHom k J)
          (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
            (baseChangeQuotientGradedHom k J) (baseChangeQuotientGradedHom_algebraMap k J)
            (isBaseChange_baseChangeQuotientGradedHom k J))
      let w₀ : Proj J₀.quotientGrading := hpb0.isoPullback.inv w
      have hw₀_map : q0 w₀ = x₀ := by
        have h1 := congrArg (fun f : _ ⟶ 𝒳 => f w) hpb0.isoPullback_inv_fst
        change (hpb0.isoPullback.inv ≫ q0) w = _ at h1
        rw [Scheme.Hom.comp_apply] at h1
        exact h1.trans hwx
      have hsing_pb0 : (Proj J₀.quotientGrading).singularLocus k =
          (𝒳.singularLocus R).comap q0 :=
        Scheme.singularLocus_eq_comap_of_isPullback hpb0
      have hw₀_sing : w₀ ∈ ((Proj J₀.quotientGrading).singularLocus k).support := by
        rw [hsing_pb0, Scheme.IdealSheafData.support_comap]
        change q0 w₀ ∈ (𝒳.singularLocus R).support
        rw [hw₀_map]
        exact hZ_sub hx₀Z
      have hker_eq : (projClosedImmersion J₀).ker = i.ker :=
        specialFiber_projClosedImmersion_ker_eq i hcov L
      let lift_hom : Proj J₀.quotientGrading ⟶ X :=
        IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
      have _ : IsIso lift_hom :=
        IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
      let e_proj : Proj J₀.quotientGrading ≅ X := asIso lift_hom
      have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
        IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
      have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) =
          (Proj J₀.quotientGrading ↘ Spec (.of k)) := by
        rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
          comp_over (projClosedImmersion J₀) (Spec (.of k))]
      have hpb_e : IsPullback e_proj.hom (Proj J₀.quotientGrading ↘ Spec (.of k))
          (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
        have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
          change Spec.map (𝟙 (CommRingCat.of k)) = 𝟙 _; simp
        rw [hid]
        exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact he_proj_over⟩
      have hsing_e : (Proj J₀.quotientGrading).singularLocus k =
          (X.singularLocus k).comap e_proj.hom :=
        Scheme.singularLocus_eq_comap_of_isPullback hpb_e
      have hew₀_sing : e_proj.hom w₀ ∈ (X.singularLocus k).support := by
        rwa [hsing_e, Scheme.IdealSheafData.support_comap] at hw₀_sing
      have hew₀_U₀ := hsing_sub hew₀_sing
      have hpre_w₀ : w₀ ∈
          Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) := by
        let Sf := (projectiveSpaceUniversalFamily k r).pullback i
        have hpre_i : i ⁻¹ᵁ projectiveSpaceBasicOpen k r 0 =
            Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) := by
          have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
            Sf.sections Sf.isGeneratingSectionFamily 0
          rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
        have hpre_j0 : Proj.basicOpen J₀.quotientGrading
              (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) =
            e_proj.hom ⁻¹ᵁ (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)) := by
          rw [← hpre_i, ← Scheme.Hom.comp_preimage, he_proj_i,
            projClosedImmersion_preimage_basicOpen J₀ 0]
        rwa [hpre_j0]
      have hpre_q0 : q0 ⁻¹ᵁ U₀_𝒳 =
          Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) := by
        dsimp only [q0, U₀_𝒳, J₀]
        rw [Proj.map_preimage_basicOpen, baseChangeQuotientGradedHom_mk, MvPolynomial.map_X]
      rw [← hpre_q0] at hpre_w₀
      exact hw₀_map ▸ hpre_w₀
    have hx_U₀ : x ∈ U₀_𝒳 := hx_spec.mem_open U₀_𝒳.isOpen hx₀_U₀
    -- Pass to `Spec B₀` via `projChartIsoSpec J 0` and apply Section 3 at `M₀ ≥ p₀`.
    let I_R := J.toIdeal.map (TauCeti.dehomogenize 0)
    let B₀ := MvPolynomial (Fin r) R ⧸ I_R
    let e0 : U₀_𝒳.toScheme ≅ Spec (.of B₀) := projChartIsoSpec J 0
    have he0_over : e0.inv ≫ U₀_𝒳.ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R B₀)) :=
      projChartIsoSpec_hom_over J 0
    let px : Spec (.of B₀) := e0.hom ⟨x, hx_U₀⟩
    let p₀_pt : Spec (.of B₀) := e0.hom ⟨x₀, hx₀_U₀⟩
    have hpx_le_p₀ : px.asIdeal ≤ p₀_pt.asIdeal := by
      have hspec_U : (⟨x, hx_U₀⟩ : U₀_𝒳.toScheme) ⤳ ⟨x₀, hx₀_U₀⟩ :=
        (U₀_𝒳.ι.isOpenEmbedding.isInducing.specializes_iff).mp hx_spec
      exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hspec_U.map e0.hom.continuous)
    have hfit_le_px : fittingIdeal B₀ Ω[B₀⁄R] 1 ≤ px.asIdeal :=
      fittingIdeal_le_of_mem_singularLocus_projChart R J 0 hx_U₀ hx_sing
    -- `algebraMap R B₀ X ∉ px.asIdeal` while `algebraMap R B₀ X ∈ p₀_pt.asIdeal`.
    have hpx_over : px.asIdeal.comap (algebraMap R B₀) = ⊥ := by
      have h1 : (Spec.map (CommRingCat.ofHom (algebraMap R B₀))) px = π x := by
        rw [← he0_over, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        have hinv : e0.inv px = ⟨x, hx_U₀⟩ := by
          change (e0.hom ≫ e0.inv) ⟨x, hx_U₀⟩ = ⟨x, hx_U₀⟩
          rw [Iso.hom_inv_id]; rfl
        rw [hinv]; rfl
      exact congrArg PrimeSpectrum.asIdeal (h1.trans hπx)
    have hp₀_over : p₀_pt.asIdeal.comap (algebraMap R B₀) = IsLocalRing.maximalIdeal R := by
      have h1 : (Spec.map (CommRingCat.ofHom (algebraMap R B₀))) p₀_pt = π x₀ := by
        rw [← he0_over, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        have hinv : e0.inv p₀_pt = ⟨x₀, hx₀_U₀⟩ := by
          change (e0.hom ≫ e0.inv) ⟨x₀, hx₀_U₀⟩ = ⟨x₀, hx₀_U₀⟩
          rw [Iso.hom_inv_id]; rfl
        rw [hinv]; rfl
      exact congrArg PrimeSpectrum.asIdeal (h1.trans hπx₀)
    have ht_not_px : algebraMap R B₀ PowerSeries.X ∉ px.asIdeal := by
      intro hmem
      have h0 : (PowerSeries.X : R) ∈ (⊥ : Ideal R) := hpx_over ▸ hmem
      exact PowerSeries.X_ne_zero (Ideal.mem_bot.mp h0)
    -- Pick a maximal ideal `M₀ ≥ p₀_pt.asIdeal` of `B₀`, reduce mod `t` to a singular `m`.
    obtain ⟨M₀, hM₀_max, hp₀_le_M₀⟩ := Ideal.exists_le_maximal p₀_pt.asIdeal p₀_pt.isPrime.ne_top
    have ht_in_M₀ : algebraMap R B₀ PowerSeries.X ∈ M₀ := by
      refine hp₀_le_M₀ ?_
      change PowerSeries.X ∈ p₀_pt.asIdeal.comap (algebraMap R B₀)
      rw [hp₀_over, PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.subset_span rfl
    let π_c : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) k :=
      MvPolynomial.map PowerSeries.constantCoeff
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let I₀ := RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0)
    have hI_R_map_πc : I_R.map π_c = I₀ := by
      have hcomp : π_c = (polyArtinZeroEquiv k r).toRingHom.comp (powerSeriesChartProj k r 0) := by
        apply MvPolynomial.ringHom_ext
        · intro f
          apply (polyArtinZeroEquiv k r).symm.injective
          change (polyArtinZeroEquiv k r).symm
              (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C f)) =
            (polyArtinZeroEquiv k r).symm ((polyArtinZeroEquiv k r)
              (MvPolynomial.map
                (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
                (MvPolynomial.C f)))
          rw [AlgEquiv.symm_apply_apply, MvPolynomial.map_C, MvPolynomial.map_C,
            polyArtinZeroEquiv_symm_C]
          congr 1
          apply (artinZeroEquiv k).injective
          rw [AlgEquiv.apply_symm_apply]
          rfl
        · intro a
          apply (polyArtinZeroEquiv k r).symm.injective
          change (polyArtinZeroEquiv k r).symm
              (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.X a)) =
            (polyArtinZeroEquiv k r).symm ((polyArtinZeroEquiv k r)
              (MvPolynomial.map
                (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 1}))
                (MvPolynomial.X a)))
          rw [AlgEquiv.symm_apply_apply, MvPolynomial.map_X, MvPolynomial.map_X,
            polyArtinZeroEquiv_symm_X]
      rw [hcomp, ← Ideal.map_map, (hrec 0).1, L.base₀]
    obtain ⟨m, hm_max, hIm, hM₀_eq, hfit_mB₀⟩ :=
      exists_specialFiber_sing_of_maximal_projChart hI_R_map_πc M₀ ht_in_M₀
        (hfit_le_px.trans (hpx_le_p₀.trans hp₀_le_M₀))
    -- Apply `nodal_chart_hypotheses_and_lci` + Section 3 to obtain `s ∉ M₀` with `s * t ∈ Fitt₁`.
    obtain ⟨hsyn0, hunram0, _⟩ := nodal_chart_hypotheses_and_lci hr i 0
    let mB' := m.map (Ideal.Quotient.mk I₀)
    have _ : mB'.IsMaximal := by
      have hcomap_mB' : mB'.comap (Ideal.Quotient.mk I₀) = m := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        exact sup_eq_left.mpr (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact hIm)
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m
          (hcomap_mB' ▸ show Ideal.Quotient.mk I₀ 1 ∈ mB' by rwa [map_one]) isUnit_one),
        fun K' b hK' hb_not hb_in => ?_⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hp_not : p ∉ m := fun hp => hb_not (Ideal.mem_map_of_mem _ hp)
      have hlt : m < K'.comap (Ideal.Quotient.mk I₀) :=
        lt_of_le_of_ne (fun q hq => hK' (Ideal.mem_map_of_mem _ hq))
          (fun heq => hp_not (heq ▸ hb_in))
      have h1 : (1 : MvPolynomial (Fin r) k) ∈ K'.comap (Ideal.Quotient.mk I₀) :=
        (hm_max.out.2 _ hlt) ▸ trivial
      simpa only [Ideal.mem_comap, map_one] using h1
    obtain ⟨a, ha, hstd_a⟩ := hsyn0 mB'
    have hfit_loc_ne :
        fittingIdeal (Localization.AtPrime mB') Ω[(Localization.AtPrime mB')⁄k] 1 ≠ ⊤ := by
      let A₀ := MvPolynomial (Fin r) k ⧸ I₀
      rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k A₀
        (Localization.AtPrime mB')).fittingIdeal_eq_map 1]
      intro htop
      have h1 : (1 : Localization.AtPrime mB') ∈
          (fittingIdeal A₀ Ω[A₀⁄k] 1).map (algebraMap A₀ (Localization.AtPrime mB')) :=
        htop ▸ trivial
      rw [← map_one (algebraMap A₀ (Localization.AtPrime mB')),
        IsLocalization.algebraMap_mem_map_algebraMap_iff mB'.primeCompl] at h1
      obtain ⟨u, hu, hu_mem⟩ := h1
      rw [mul_one] at hu_mem
      exact hu (hfit_mB₀ hu_mem)
    obtain ⟨s, hs_not, hs_mul⟩ :=
      exists_notMem_mul_X_mem_fittingIdeal_at_node hr L (hrec 0).1 (hrec 1).1 m hIm a ha
        (hSyn := hstd_a) (hUnram := hunram0) hfit_loc_ne (hsm m hIm hfit_mB₀)
    rw [← hM₀_eq] at hs_not
    have hmem_px : s * algebraMap R B₀ PowerSeries.X ∈ px.asIdeal := hfit_le_px hs_mul
    rcases px.isPrime.mem_or_mem hmem_px with hs_px | ht_px
    · exact hs_not (hp₀_le_M₀ (hpx_le_p₀ hs_px))
    · exact ht_not_px ht_px
  have hsm_K : Smooth (Proj J_K.quotientGrading ↘ Spec (.of K)) :=
    (Scheme.singularLocus_eq_top_iff_smooth (R := K) (X := Proj J_K.quotientGrading)).mp hsing_K_top
  have hsm1_K : SmoothOfRelativeDimension 1 (Proj J_K.quotientGrading ↘ Spec (.of K)) :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr ⟨hsm_K, inferInstance⟩
  have hsm1_gen : SmoothOfRelativeDimension 1 (genericFiber R K π).hom := by
    have _ : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hcomp : (projBaseChangeIso K J).hom ≫ (genericFiber R K π).hom =
        Proj J_K.quotientGrading ↘ Spec (.of K) :=
      projBaseChangeIso_hom_genericFiber_hom K J
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
      (projBaseChangeIso K J).hom (genericFiber R K π).hom).mp (hcomp.symm ▸ hsm1_K)
  exact ⟨hsyn_π, hsm1_K, hsm1_gen⟩

end GenericSmoothness

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
