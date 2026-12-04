/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainGenus
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedField

/-!
# Riemann–Roch Spaces, Genus, and Linear Disjointness of Twisted Plumbings

For the generic-fiber function field `twistedChainField e u₀ g` of a twisted `A_{e-1}`-smoothed
chain of `g ≥ 1` copies of an elliptic function field `E / K` over `L' = LaurentSeries K`, we
prove under standard Lean axioms:

* `PaperLib.AlgebraicGeometry.twistedChainPolesDivisor`: the pole divisor of a pulled-back
  degree-`1` chain section in `twistedChainField e u₀ g`.
* `PaperLib.AlgebraicGeometry.twistedChainSectionSubspace_le_riemannRochSpace` and
  `PaperLib.AlgebraicGeometry.riemannRochSpace_le_twistedChainSectionSubspace`: inclusion bounds
  between `twistedChainSectionSubspace e u₀ g m` and `riemannRochSpace (m • poles xF')` for
  degree-`1` base sections `xChain₁`.
* `PaperLib.AlgebraicGeometry.riemannRochSpace_nsmul_poles_eq_twistedChainSectionSubspace`:
  `riemannRochSpace (m • poles xF') = twistedChainSectionSubspace e u₀ g m` for every `m ≥ 1`.
* `PaperLib.AlgebraicGeometry.degree_poles_and_genus_twistedChainField`:
  `Divisor.degree (poles xF') = ellipticPoleDegree K * g` and
  `genus (LaurentSeries K) (twistedChainField e u₀ g) = g`.
* `PaperLib.AlgebraicGeometry.genus_twistedChainField`:
  `genus (LaurentSeries K) (twistedChainField e u₀ g) = g`.
* `PaperLib.AlgebraicGeometry.linearDisjoint_chainField_twisted`: `chainField 1 g` (via
  `chainFieldBaseChange`) and `LaurentSeries K` (as base-changed scalar field) are linearly
  disjoint over `LaurentSeries K` (embedded via `laurentSubst he u₀`) inside
  `twistedChainField e u₀ g`.
-/

public section

open _root_.AlgebraicGeometry
open scoped IntermediateField

namespace PaperLib.AlgebraicGeometry

universe u

section TwistedRiemannRochAndGenus

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : TauCeti.IsFunctionField K E)
variable (O : TauCeti.Place K E)
variable {p q : TauCeti.Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The constant section `1` belongs to `twistedChainSectionSpace e u₀ g 0`. -/
theorem one_mem_twistedChainSectionSpace {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    (1 : Fin g → PowerSeries E) ∈ twistedChainSectionSpace hE O hup huq he u₀ g 0 := by
  refine ⟨fun i n P hne ↦ ?_, fun i _ ↦ ⟨1, by simp, by simp⟩⟩
  change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
  rw [PowerSeries.coeff_one] at hne
  have hn0 : n = 0 := by by_contra h; simp [h] at hne
  subst hn0; simp [PowerSeries.coeff_one]

/-- The pole divisor of the pulled-back base function `xF'` in `twistedChainField e u₀ g`. -/
@[expose]
noncomputable def twistedChainPolesDivisor
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    (hFF : TauCeti.IsFunctionField (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g))
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g)
      (twistedChainRingToAlg hE O hup huq he u₀ g
        ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
          ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩) ≠ 0) :
    TauCeti.Divisor (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g) :=
  TauCeti.Divisor.poles hFF
    (Units.mk0
      (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
        (twistedChainField hE O hup huq he u₀ g)
        (twistedChainRingToAlg hE O hup huq he u₀ g
          ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
            ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩))
      hx_ne)

/-- Unfolding lemma for `twistedChainPolesDivisor`. -/
theorem twistedChainPolesDivisor_def
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    (hFF : TauCeti.IsFunctionField (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g))
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g)
      (twistedChainRingToAlg hE O hup huq he u₀ g
        ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
          ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩) ≠ 0) :
    twistedChainPolesDivisor hE O hup huq he u₀ hFF hx_mem₁ hx_ne =
      TauCeti.Divisor.poles hFF
        (Units.mk0
          (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
            (twistedChainField hE O hup huq he u₀ g)
            (twistedChainRingToAlg hE O hup huq he u₀ g
              ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
                ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩))
          hx_ne) :=
  rfl

/-- Pushing forward integrality over `L[y₁]` along a ring homomorphism `ι : F₁ →+* F₂` sending
`L` into `L'` and `y₁ ↦ y₂`. -/
private theorem isIntegral_adjoin_map {k₁ k₂ F₁ F₂ : Type u} [Field k₁] [Field k₂]
    [Field F₁] [Field F₂] [Algebra k₁ F₁] [Algebra k₂ F₂]
    (ι : F₁ →+* F₂) (σ : k₁ →+* k₂)
    (hcomm : ∀ c : k₁, ι (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (σ c))
    {y₁ : F₁} {y₂ : F₂} (hy : ι y₁ = y₂) {z : F₁}
    (hz : IsIntegral (Algebra.adjoin k₁ ({y₁} : Set F₁)) z) :
    IsIntegral (Algebra.adjoin k₂ ({y₂} : Set F₂)) (ι z) := by
  have hmem : ∀ a ∈ Algebra.adjoin k₁ ({y₁} : Set F₁),
      ι a ∈ Algebra.adjoin k₂ ({y₂} : Set F₂) := by
    intro a ha
    refine Algebra.adjoin_induction
      (fun u hu ↦ by
        rcases Set.mem_singleton_iff.mp hu with rfl
        rw [hy]; exact Algebra.subset_adjoin rfl)
      (fun c ↦ by rw [hcomm c]; exact Subalgebra.algebraMap_mem _ _)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Subalgebra.add_mem _ h1 h2)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2)
      ha
  let φ : Algebra.adjoin k₁ ({y₁} : Set F₁) →+* Algebra.adjoin k₂ ({y₂} : Set F₂) :=
    (ι.comp (Algebra.adjoin k₁ ({y₁} : Set F₁)).val.toRingHom).codRestrict _
      (fun a ↦ hmem a.1 a.2)
  obtain ⟨P, hPmon, hPeval⟩ := hz
  refine ⟨P.map φ, hPmon.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap (Algebra.adjoin k₂ ({y₂} : Set F₂)) F₂).comp φ =
      ι.comp (algebraMap (Algebra.adjoin k₁ ({y₁} : Set F₁)) F₁) := rfl
  rw [hcomp, ← Polynomial.hom_eval₂, hPeval, map_zero]

/-- For every `m : ℕ`, `twistedChainSectionSubspace e u₀ g m ≤ riemannRochSpace (m • B')`
whenever the corresponding inclusion holds on the untwisted chain and the twisted section subspace
is spanned by the base-changed untwisted sections. -/
theorem twistedChainSectionSubspace_le_riemannRochSpace
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} [NeZero g]
    (hFF₁ : TauCeti.IsFunctionField (LaurentSeries K)
      (chainField hE O hup huq le_rfl g))
    (hFF' : TauCeti.IsFunctionField (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g))
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx₁_ne : algebraMap (chainAlg hE O hup huq le_rfl g)
      (chainField hE O hup huq le_rfl g)
      (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩) ≠ 0)
    (hx'_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g)
      (twistedChainRingToAlg hE O hup huq he u₀ g
        ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
          ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩) ≠ 0)
    (hsub₁ : chainSectionSubspace hE O hup huq le_rfl (g := g) m ≤
      TauCeti.riemannRochSpace
        (m • TauCeti.Divisor.poles hFF₁
          (Units.mk0
            (algebraMap (chainAlg hE O hup huq le_rfl g)
              (chainField hE O hup huq le_rfl g)
              (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩))
            hx₁_ne)))
    (hspan : twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m =
      Submodule.span (LaurentSeries K)
        (chainFieldBaseChange hE O hup huq he u₀ ''
          (chainSectionSubspace hE O hup huq le_rfl (g := g) m : Set _))) :
    twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m ≤
      TauCeti.riemannRochSpace
        (m • twistedChainPolesDivisor hE O hup huq he u₀ hFF' hx_mem₁ hx'_ne) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xF₁ : chainField hE O hup huq le_rfl g :=
    algebraMap (chainAlg hE O hup huq le_rfl g) _
      (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩)
  let xChain' : Fin g → PowerSeries E := fun i ↦ substUnitPow he u₀ (xChain₁ i)
  have hx' : xChain' ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1 :=
    pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁
  let xF' : twistedChainField hE O hup huq he u₀ g :=
    algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
      (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain', ⟨1, hx'⟩⟩)
  have hxF_eq : chainFieldBaseChange hE O hup huq he u₀ (g := g) xF₁ = xF' := by
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
      laurentSubst_ofPowerSeries, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
  rw [hspan]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ TauCeti.riemannRochSpace
      (m • TauCeti.Divisor.poles hFF₁ (Units.mk0 xF₁ hx₁_ne)) :=
    hsub₁ hz
  rw [mem_riemannRochSpace_nsmul_poles_iff_isIntegral hFF₁ hx₁_ne] at hz'
  rw [twistedChainPolesDivisor_def, SetLike.mem_coe,
    mem_riemannRochSpace_nsmul_poles_iff_isIntegral hFF' hx'_ne]
  refine ⟨isIntegral_adjoin_map (chainFieldBaseChange hE O hup huq he u₀ (g := g))
      (laurentSubst he u₀) (chainFieldBaseChange_scalar hE O hup huq he u₀) hxF_eq hz'.1, ?_⟩
  have hprod : chainFieldBaseChange hE O hup huq he u₀ (g := g) (z * (xF₁⁻¹) ^ m) =
      chainFieldBaseChange hE O hup huq he u₀ (g := g) z * (xF'⁻¹) ^ m := by
    rw [map_mul, map_pow, map_inv₀, hxF_eq]
  rw [← hprod]
  exact isIntegral_adjoin_map (chainFieldBaseChange hE O hup huq he u₀ (g := g))
    (laurentSubst he u₀) (chainFieldBaseChange_scalar hE O hup huq he u₀)
    (by rw [map_inv₀, hxF_eq]) hz'.2

omit [IsAlgClosed K] in
/-- Injectivity of `PowerSeries.map f` for an injective ring homomorphism `f`. -/
private theorem injective_powerSeries_map_tw {R S : Type u} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) : Function.Injective (PowerSeries.map f) := by
  intro a b hab
  refine PowerSeries.ext fun n ↦ hf ?_
  have h1 := congrArg (PowerSeries.coeff n) hab
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1

omit [IsAlgClosed K] in
/-- Lifting a subring `R ⊆ F` generated by `PowerSeries K` and one element `y` into
`PowerSeries A` for any subring embedding `j : A →+* E` containing `K`. -/
private theorem exists_hom_to_powerSeries_subring_tw {F A : Type u} [Field F] [CommRing A]
    [Algebra (LaurentSeries K) F]
    (j : A →+* E) (hj : Function.Injective j)
    (algKA : K →+* A) (halg : j.comp algKA = algebraMap K E)
    (ev : F →+* LaurentSeries E)
    (hev_ps : ∀ p : PowerSeries K,
      ev (algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) =
        HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) p))
    {y : F} {yPS : PowerSeries A}
    (hy : HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j yPS) = ev y) :
    let R : Subring F := Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
    ∃ φ : R →+* PowerSeries A, ∀ r : R,
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (φ r)) = ev r.1 := by
  dsimp only
  let R : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
  let ι : PowerSeries A →+* LaurentSeries E :=
    (HahnSeries.ofPowerSeries ℤ E).comp (PowerSeries.map j)
  have hinj : Function.Injective ι := fun a b hab ↦
    injective_powerSeries_map_tw j hj (HahnSeries.ofPowerSeries_injective (Γ := ℤ) hab)
  have hmem : ∀ r ∈ R, ev r ∈ ι.range := by
    intro r hr
    have hle : R ≤ ι.range.comap ev := by
      rw [Subring.closure_le]
      rintro u (⟨p, rfl⟩ | rfl)
      · refine ⟨PowerSeries.map algKA p, ?_⟩
        change HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (PowerSeries.map algKA p)) = _
        rw [hev_ps p]
        exact congrArg (HahnSeries.ofPowerSeries ℤ E) (PowerSeries.ext fun t ↦ by
          rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
          exact RingHom.congr_fun halg (PowerSeries.coeff t p))
      · exact ⟨yPS, hy⟩
    exact hle hr
  let eqv : PowerSeries A ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let φ : R →+* PowerSeries A :=
    eqv.symm.toRingHom.comp ((ev.comp R.subtype).codRestrict ι.range fun r ↦ hmem r.1 r.2)
  refine ⟨φ, fun r ↦ ?_⟩
  exact congrArg Subtype.val (eqv.apply_symm_apply
    (((ev.comp R.subtype).codRestrict ι.range fun u ↦ hmem u.1 u.2) r))

omit [IsAlgClosed K] in
/-- Transferring integrality over a subring `R ⊆ F` to a monic polynomial over `PowerSeries A`. -/
private theorem exists_monic_annihilating_powerSeries_subring_tw {F A : Type u} [Field F]
    [CommRing A] {R : Subring F} {ev : F →+* LaurentSeries E} {j : A →+* E}
    (φ : R →+* PowerSeries A)
    (hφ : ∀ r : R, HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (φ r)) = ev r.1)
    {z : F} {w : PowerSeries E} (hw : HahnSeries.ofPowerSeries ℤ E w = ev z)
    (hz : IsIntegral R z) :
    ∃ Q : Polynomial (PowerSeries A),
      Q.Monic ∧ Polynomial.eval₂ (PowerSeries.map j) w Q = 0 := by
  obtain ⟨P, hPmon, hPeval⟩ := hz
  refine ⟨P.map φ, hPmon.map φ, ?_⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hw]
  have hcomp : ((HahnSeries.ofPowerSeries ℤ E).comp (PowerSeries.map j)).comp φ =
      ev.comp R.subtype :=
    RingHom.ext fun r ↦ hφ r
  rw [hcomp]
  have hmap := congrArg ev hPeval
  rw [map_zero, Polynomial.hom_eval₂] at hmap
  exact hmap

/-- Helper for `riemannRochSpace_le_twistedChainSectionSubspace`: pole bound at `O`. -/
private theorem twisted_pole_at_O {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    {fE : E} (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    {M0 m : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'M : sb' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : twistedChainField hE O hup huq he u₀ g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (s i) = twistedChainEval hE O hup huq he u₀ i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hx_ne : (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g)
      (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)) ≠ 0)
    (hz'_neg : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {(algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g)
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩))⁻¹}))
      (z' * ((algebraMap (twistedChainAlg hE O hup huq he u₀ g)
        (twistedChainField hE O hup huq he u₀ g)
        (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩))⁻¹) ^ m))
    (i : Fin g) (n : ℕ) (hsn0 : PowerSeries.coeff n (s i) ≠ 0) :
    -((ellipticPoleDegree K * m : ℕ) : ℤ) ≤ O.ord (PowerSeries.coeff n (s i)) := by
  let F := twistedChainField hE O hup huq he u₀ g
  let xF : F := algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
    (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, TauCeti.Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  obtain ⟨uO, _, huO⟩ := O.exists_ne_zero_ord_eq 1
  obtain ⟨invX, hinvX⟩ : ∃ invX : PowerSeries O.integers,
      xChain i * PowerSeries.map O.integers.subtype invX = 1 := by
    let uO_ps : PowerSeries O.integers := PowerSeries.mk fun r ↦
      ⟨fE⁻¹ * PowerSeries.coeff r (xChain i), by
        rw [O.mem_integers_iff_ord_nonneg]
        by_cases hc : PowerSeries.coeff r (xChain i) = 0
        · simp [hc]
        · rw [O.ord_mul (inv_ne_zero hfE_ne) hc, O.ord_inv, hfE_ord]
          have hO := (hx_mem.1 i r O hc).1 rfl
          rw [mul_one] at hO; omega⟩
    have huO_const : PowerSeries.constantCoeff uO_ps = 1 := by
      apply Subtype.ext
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hx_const i, inv_mul_cancel₀ hfE_ne]
    have huO_unit : IsUnit uO_ps :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (huO_const ▸ isUnit_one)
    let fEinvO : O.integers := ⟨fE⁻¹, by
      rw [O.mem_integers_iff_ord_nonneg, O.ord_inv, hfE_ord]
      have := four_le_ellipticPoleDegree K; omega⟩
    refine ⟨PowerSeries.C fEinvO * (IsUnit.unit huO_unit)⁻¹.val, ?_⟩
    have hmap_uO : PowerSeries.map O.integers.subtype uO_ps = PowerSeries.C fE⁻¹ * xChain i := by
      ext r; simp [uO_ps, PowerSeries.coeff_C_mul]
    have hmul1 : PowerSeries.map O.integers.subtype uO_ps *
        PowerSeries.map O.integers.subtype (IsUnit.unit huO_unit)⁻¹.val = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    simp only [map_mul, PowerSeries.map_C]
    change xChain i * (PowerSeries.C fE⁻¹ * PowerSeries.map O.integers.subtype _) = 1
    rw [← mul_assoc, mul_comm (xChain i), ← hmap_uO, hmul1]
  have hinv_eq : HahnSeries.ofPowerSeries ℤ E (PowerSeries.map O.integers.subtype invX) =
      twistedChainEval hE O hup huq he u₀ i xF⁻¹ := by
    have hxneE : twistedChainEval hE O hup huq he u₀ i xF ≠ 0 :=
      fun h0 ↦ hx_ne ((twistedChainEval hE O hup huq he u₀ i).injective (by rwa [map_zero]))
    apply mul_left_cancel₀ hxneE
    rw [← map_mul, mul_inv_cancel₀ hx_ne, map_one, twistedChainEval_algebraMap,
      twistedChainRingToAlg_val_apply, ← map_mul, hinvX, map_one]
  let algKO : K →+* O.integers :=
    { toFun := fun c ↦
        ⟨algebraMap K E c, by rw [O.mem_integers_iff_ord_nonneg, O.ord_algebraMap]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  obtain ⟨φO, hφO_spec⟩ :=
    exists_hom_to_powerSeries_subring_tw O.integers.subtype Subtype.val_injective
      algKO rfl (twistedChainEval hE O hup huq he u₀ i)
      (fun p ↦ by rw [twistedChainEval_scalar, laurentMap_ofPowerSeries]) hinv_eq
  let wO : PowerSeries E := s i * PowerSeries.map O.integers.subtype (invX ^ m)
  have hwO_eval : HahnSeries.ofPowerSeries ℤ E wO =
      twistedChainEval hE O hup huq he u₀ i (z' * (xF⁻¹) ^ m) := by
    simp only [wO, map_mul, map_pow, hs_eval i, hinv_eq]
  obtain ⟨Q, hQmon, hQ_wO⟩ :=
    exists_monic_annihilating_powerSeries_subring_tw φO hφO_spec hwO_eval hz'_neg
  obtain ⟨aO, haO_map⟩ : ∃ aO : PowerSeries O.integers,
      PowerSeries.map O.integers.subtype aO = PowerSeries.C ((fE⁻¹) ^ M0) * sa' i := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨(fE⁻¹) ^ M0 * PowerSeries.coeff r (sa' i), ?_⟩, ?_⟩
    · rw [O.mem_integers_iff_ord_nonneg]
      by_cases hc : PowerSeries.coeff r (sa' i) = 0
      · simp [hc]
      · rw [O.ord_mul (pow_ne_zero M0 (inv_ne_zero hfE_ne)) hc,
          O.ord_pow fE⁻¹ M0, O.ord_inv, hfE_ord]
        have hordO := (hsa'M.1 i r O hc).1 rfl
        have : ((ellipticPoleDegree K * M0 : ℕ) : ℤ) =
            (M0 : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
        linarith
    · ext r; simp [PowerSeries.coeff_C_mul]
  obtain ⟨bO, hbO_map, hbO_ne⟩ : ∃ bO : PowerSeries O.integers,
      PowerSeries.map O.integers.subtype bO = PowerSeries.C ((fE⁻¹) ^ M0) * sb' i ∧ bO ≠ 0 := by
    let b0 : PowerSeries O.integers := PowerSeries.mk fun r ↦
      ⟨(fE⁻¹) ^ M0 * PowerSeries.coeff r (sb' i), by
        rw [O.mem_integers_iff_ord_nonneg]
        by_cases hc : PowerSeries.coeff r (sb' i) = 0
        · simp [hc]
        · rw [O.ord_mul (pow_ne_zero M0 (inv_ne_zero hfE_ne)) hc,
            O.ord_pow fE⁻¹ M0, O.ord_inv, hfE_ord]
          have hordO := (hsb'M.1 i r O hc).1 rfl
          have : ((ellipticPoleDegree K * M0 : ℕ) : ℤ) =
              (M0 : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
          linarith⟩
    refine ⟨b0, by ext r; simp [b0, PowerSeries.coeff_C_mul], fun h0 ↦ hsb'_ne i ?_⟩
    ext r
    have hr := congrArg (fun t : PowerSeries O.integers ↦ (PowerSeries.coeff r t).1) h0
    simp only [b0, PowerSeries.coeff_mk, map_zero, ZeroMemClass.coe_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero M0 (inv_ne_zero hfE_ne))
  have hbO_mul : PowerSeries.map O.integers.subtype bO * wO =
      PowerSeries.map O.integers.subtype (aO * invX ^ m) := by
    rw [map_mul, hbO_map, haO_map]
    simp only [wO]
    rw [mul_assoc, ← mul_assoc (sb' i), hsb_mul_s i, mul_assoc]
  have hwO_int : ∀ r : ℕ, PowerSeries.coeff r wO ∈ O.integers :=
    coeff_mem_integers_of_isIntegral_powerSeries hE O huO hbO_ne hbO_mul hQmon hQ_wO
  have hs_eq_wO : s i = wO * (xChain i) ^ m := by
    simp only [wO, map_pow, mul_assoc, ← mul_pow, mul_comm (PowerSeries.map _ invX), hinvX,
      one_pow, mul_one]
  have hxpow_mem : ∀ r : ℕ, (fun j : Fin g ↦ xChain j ^ r) ∈
      twistedChainSectionSpace hE O hup huq he u₀ g r := fun r ↦ by
    induction r with
    | zero => exact one_mem_twistedChainSectionSpace hE O hup huq he u₀ g
    | succ r ih => exact mul_mem_twistedChainSectionSpace hE O hup huq he u₀ ih hx_mem
  have hmul_O : (fE⁻¹) ^ m * PowerSeries.coeff n (s i) ∈ O.integers := by
    rw [hs_eq_wO, PowerSeries.coeff_mul, Finset.mul_sum]
    refine O.integers.toSubring.sum_mem fun jj _ ↦ ?_
    have heq : (fE⁻¹) ^ m * (PowerSeries.coeff jj.1 wO *
        PowerSeries.coeff jj.2 (xChain i ^ m)) =
        PowerSeries.coeff jj.1 wO * ((fE⁻¹) ^ m * PowerSeries.coeff jj.2 (xChain i ^ m)) := by
      ring
    rw [heq]
    refine O.integers.toSubring.mul_mem (hwO_int jj.1) ?_
    change (fE⁻¹) ^ m * PowerSeries.coeff jj.2 (xChain i ^ m) ∈ O.integers
    rw [O.mem_integers_iff_ord_nonneg]
    by_cases h2 : PowerSeries.coeff jj.2 (xChain i ^ m) = 0
    · simp [h2]
    · have hord := ((hxpow_mem m).1 i jj.2 O h2).1 rfl
      rw [O.ord_mul (pow_ne_zero m (inv_ne_zero hfE_ne)) h2,
        O.ord_pow fE⁻¹ m, O.ord_inv, hfE_ord]
      have : ((ellipticPoleDegree K * m : ℕ) : ℤ) =
          (m : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
      linarith
  have hord_mul : 0 ≤ O.ord ((fE⁻¹) ^ m * PowerSeries.coeff n (s i)) :=
    O.mem_integers_iff_ord_nonneg.mp hmul_O
  rw [O.ord_mul (pow_ne_zero m (inv_ne_zero hfE_ne)) hsn0,
    O.ord_pow fE⁻¹ m, O.ord_inv, hfE_ord] at hord_mul
  have : ((ellipticPoleDegree K * m : ℕ) : ℤ) =
      (m : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
  linarith

/-- Helper for `riemannRochSpace_le_twistedChainSectionSubspace`: regularity away from `O` and
nodes. -/
private theorem twisted_reg_away_from_O {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g]
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    {M0 : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'M : sb' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : twistedChainField hE O hup huq he u₀ g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (s i) = twistedChainEval hE O hup huq he u₀ i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hz'_pos : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g)
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)})) z')
    (i : Fin g) (n : ℕ) (v : TauCeti.Place K E)
    (hvO : v ≠ O) (hvp : i.1 = 0 ∨ v ≠ p) (hvq : i.1 + 1 = g ∨ v ≠ q) :
    0 ≤ v.ord (PowerSeries.coeff n (s i)) := by
  obtain ⟨uv, _, huv⟩ := v.exists_ne_zero_ord_eq 1
  obtain ⟨xPS, hxPS⟩ : ∃ xPS : PowerSeries v.integers,
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.map v.integers.subtype xPS) =
        twistedChainEval hE O hup huq he u₀ i
          (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
            (twistedChainField hE O hup huq he u₀ g)
            (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)) := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨PowerSeries.coeff r (xChain i), ?_⟩, ?_⟩
    · rw [v.mem_integers_iff_ord_nonneg]
      by_cases h0 : PowerSeries.coeff r (xChain i) = 0
      · simp [h0]
      · exact (hx_mem.1 i r v h0).2 hvO hvp hvq
    · rw [twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
      exact congrArg (HahnSeries.ofPowerSeries ℤ E) (PowerSeries.ext fun r ↦ by simp)
  let algKv : K →+* v.integers :=
    { toFun := fun c ↦
        ⟨algebraMap K E c, by rw [v.mem_integers_iff_ord_nonneg, v.ord_algebraMap]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  obtain ⟨φv, hφv_spec⟩ :=
    exists_hom_to_powerSeries_subring_tw v.integers.subtype Subtype.val_injective
      algKv rfl (twistedChainEval hE O hup huq he u₀ i)
      (fun p ↦ by rw [twistedChainEval_scalar, laurentMap_ofPowerSeries]) hxPS
  obtain ⟨P, hPmon, hP_s⟩ :=
    exists_monic_annihilating_powerSeries_subring_tw φv hφv_spec (hs_eval i) hz'_pos
  obtain ⟨av, hav_map⟩ : ∃ av : PowerSeries v.integers,
      PowerSeries.map v.integers.subtype av = sa' i := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨PowerSeries.coeff r (sa' i), ?_⟩, by ext r; simp⟩
    rw [v.mem_integers_iff_ord_nonneg]
    by_cases h0 : PowerSeries.coeff r (sa' i) = 0
    · simp [h0]
    · exact (hsa'M.1 i r v h0).2 hvO hvp hvq
  obtain ⟨bv, hbv_map, hbv_ne⟩ : ∃ bv : PowerSeries v.integers,
      PowerSeries.map v.integers.subtype bv = sb' i ∧ bv ≠ 0 := by
    let b0 : PowerSeries v.integers := PowerSeries.mk fun r ↦
      ⟨PowerSeries.coeff r (sb' i), by
        rw [v.mem_integers_iff_ord_nonneg]
        by_cases h0 : PowerSeries.coeff r (sb' i) = 0
        · simp [h0]
        · exact (hsb'M.1 i r v h0).2 hvO hvp hvq⟩
    refine ⟨b0, by ext r; simp [b0], fun h0 ↦ hsb'_ne i ?_⟩
    ext r
    have hr := congrArg (fun t : PowerSeries v.integers ↦ (PowerSeries.coeff r t).1) h0
    simpa [b0] using hr
  have hbv_mul : PowerSeries.map v.integers.subtype bv * s i =
      PowerSeries.map v.integers.subtype av := by
    rw [hbv_map, hav_map, hsb_mul_s i]
  exact v.mem_integers_iff_ord_nonneg.mp
    (coeff_mem_integers_of_isIntegral_powerSeries hE v huv hbv_ne hbv_mul hPmon hP_s n)

/-- Helper for `riemannRochSpace_le_twistedChainSectionSubspace`: twisted node gluing across
bridge `i`. -/
private theorem twisted_node_glue {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g]
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    {M0 : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'M : sb' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : twistedChainField hE O hup huq he u₀ g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (s i) = twistedChainEval hE O hup huq he u₀ i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hz'_pos : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g)
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)})) z')
    (i : ℕ) (hi : i + 1 < g) :
    ∃ h : nodeSubring K e,
      twistedNodeToLeft K he u₀ h = PowerSeries.map (placeLaurentHom hE q huq).toRingHom
        (s ⟨i, by omega⟩) ∧
      twistedNodeToRight K he u₀ h = PowerSeries.map (placeLaurentHom hE p hup).toRingHom
        (s ⟨i + 1, hi⟩) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let L := LaurentSeries K
  let F := twistedChainField hE O hup huq he u₀ g
  let xF : F := algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
    (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)
  let Rpos : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap L F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF})
  obtain ⟨ha_node, haL, haR⟩ := hsa'M.2 i hi
  obtain ⟨hb_node, hbL, hbR⟩ := hsb'M.2 i hi
  have hb_node_ne : hb_node ≠ 0 := by
    intro h0
    have hL0 : PowerSeries.map (placeLaurentHom hE q huq).toRingHom (sb' ⟨i, by omega⟩) = 0 := by
      rw [← hbL, h0, map_zero]
    apply hsb'_ne ⟨i, by omega⟩
    ext r
    apply injective_placeLaurentHom hE q huq
    have h1 := congrArg (PowerSeries.coeff r) hL0
    rw [PowerSeries.coeff_map, map_zero] at h1
    exact h1.trans (map_zero _).symm
  have hRpos_in_ring : ∀ r ∈ Rpos, ∃ t : twistedChainRing hE O hup huq he u₀ g,
      algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
        (twistedChainRingToAlg hE O hup huq he u₀ g t) = r := by
    intro r hr
    refine Subring.closure_induction
      (p := fun u _ ↦ ∃ t : twistedChainRing hE O hup huq he u₀ g,
        algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
          (twistedChainRingToAlg hE O hup huq he u₀ g t) = u)
      ?_ ?_ ?_ ?_ ?_ ?_ hr
    · rintro u (⟨p, rfl⟩ | rfl)
      · refine ⟨algebraMap (PowerSeries K) (twistedChainRing hE O hup huq he u₀ g) p, ?_⟩
        apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
        rw [twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply, twistedChainEval_scalar,
          laurentMap_ofPowerSeries]
        rfl
      · exact ⟨⟨xChain, ⟨1, hx_mem⟩⟩, rfl⟩
    · exact ⟨0, by rw [RingHom.map_zero, map_zero]⟩
    · exact ⟨1, by rw [RingHom.map_one, map_one]⟩
    · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by rw [RingHom.map_add, RingHom.map_add, ht₁, ht₂]⟩
    · rintro _ _ ⟨t, ht⟩
      exact ⟨-t, by rw [RingHom.map_neg, RingHom.map_neg, ht]⟩
    · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ * t₂, by rw [RingHom.map_mul, RingHom.map_mul, ht₁, ht₂]⟩
  have hRpos_node : ∀ r : Rpos, ∃ h : nodeSubring K e,
      ∃ t : PowerSeries E,
        HahnSeries.ofPowerSeries ℤ E t = twistedChainEval hE O hup huq he u₀ ⟨i, by omega⟩ r.1 ∧
        twistedNodeToLeft K he u₀ h = PowerSeries.map (placeLaurentHom hE q huq).toRingHom t := by
    intro r
    obtain ⟨tR, htR⟩ := hRpos_in_ring r.1 r.2
    obtain ⟨mt, hmt⟩ := tR.2
    obtain ⟨h, hL, _⟩ := hmt.2 i hi
    refine ⟨h, tR.1 ⟨i, by omega⟩, ?_, hL⟩
    rw [← htR, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
  let φ_i : Rpos →+* PowerSeries E :=
    { toFun := fun r ↦ Classical.choose (Classical.choose_spec (hRpos_node r))
      map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 1))).1, map_one]
        exact map_one _)
      map_mul' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_mul, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a * b)))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).1]
        exact map_mul _ a.1 b.1)
      map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 0))).1, map_zero]
        exact map_zero _)
      map_add' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_add, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a + b)))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).1]
        exact map_add _ a.1 b.1) }
  let ψ_node : Rpos →+* nodeSubring K e :=
    { toFun := fun r ↦ Classical.choose (hRpos_node r)
      map_one' := injective_twistedNodeToLeft he u₀ (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 1))).2, map_one]
        change PowerSeries.map (placeLaurentHom hE q huq).toRingHom (φ_i 1) = 1
        rw [map_one, map_one])
      map_mul' := fun a b ↦ injective_twistedNodeToLeft he u₀ (by
        rw [map_mul, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a * b)))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).2, ← map_mul]
        exact congrArg _ (map_mul φ_i a b))
      map_zero' := injective_twistedNodeToLeft he u₀ (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 0))).2, map_zero]
        change PowerSeries.map (placeLaurentHom hE q huq).toRingHom (φ_i 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun a b ↦ injective_twistedNodeToLeft he u₀ (by
        rw [map_add, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a + b)))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).2, ← map_add]
        exact congrArg _ (map_add φ_i a b)) }
  obtain ⟨P, hPmon, hPeval⟩ := hz'_pos
  have hP_i : Polynomial.eval₂ φ_i (s ⟨i, by omega⟩) P = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, Polynomial.hom_eval₂, hs_eval ⟨i, by omega⟩]
    have hcomp : (HahnSeries.ofPowerSeries ℤ E).comp φ_i =
        (twistedChainEval hE O hup huq he u₀ ⟨i, by omega⟩).comp Rpos.subtype :=
      RingHom.ext fun r ↦ (Classical.choose_spec (Classical.choose_spec (hRpos_node r))).1
    rw [hcomp]
    have hmap := congrArg (twistedChainEval hE O hup huq he u₀ ⟨i, by omega⟩) hPeval
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    exact hmap
  have hP_node : Polynomial.eval₂ (twistedNodeToLeft K he u₀)
      (PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩))
      (P.map ψ_node) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : (twistedNodeToLeft K he u₀).comp ψ_node =
        (PowerSeries.map (placeLaurentHom hE q huq).toRingHom).comp φ_i :=
      RingHom.ext fun r ↦ (Classical.choose_spec (Classical.choose_spec (hRpos_node r))).2
    rw [hcomp, ← Polynomial.hom_eval₂, hP_i, map_zero]
  have hLmul : twistedNodeToLeft K he u₀ hb_node *
      PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) =
      twistedNodeToLeft K he u₀ ha_node := by
    rw [hbL, haL, ← map_mul, hsb_mul_s ⟨i, by omega⟩]
  have hRmul : twistedNodeToRight K he u₀ hb_node *
      PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩) =
      twistedNodeToRight K he u₀ ha_node := by
    rw [hbR, haR, ← map_mul, hsb_mul_s ⟨i + 1, hi⟩]
  exact twistedNode_glue_of_isIntegral he u₀ hb_node_ne hLmul hRmul (hPmon.map ψ_node) hP_node

/-- Every element of `riemannRochSpace (m • poles xF')` lies in
`twistedChainSectionSubspace e u₀ g m`. -/
theorem riemannRochSpace_le_twistedChainSectionSubspace
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    (hFF : TauCeti.IsFunctionField (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g))
    {fE : E}
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_const₁ : ∀ i : Fin g, PowerSeries.constantCoeff (xChain₁ i) = fE)
    (hx_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g)
      (twistedChainRingToAlg hE O hup huq he u₀ g
        ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
          ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩) ≠ 0)
    (m : ℕ) :
    TauCeti.riemannRochSpace
        (m • twistedChainPolesDivisor hE O hup huq he u₀ hFF hx_mem₁ hx_ne) ≤
      twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m := by
  dsimp only [twistedChainPolesDivisor]
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xChain : Fin g → PowerSeries E := fun i ↦ substUnitPow he u₀ (xChain₁ i)
  have hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1 :=
    pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁
  have hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE := fun i ↦ by
    rw [constantCoeff_substUnitPow, hx_const₁ i]
  let F := twistedChainField hE O hup huq he u₀ g
  let xF : F := algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
    (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain, ⟨1, hx_mem⟩⟩)
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; exact Submodule.zero_mem _
  obtain ⟨hz_pos, hz_neg⟩ :=
    (mem_riemannRochSpace_nsmul_poles_iff_isIntegral hFF hx_ne m z).mp hz
  obtain ⟨k₁, hk₁⟩ := exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin hz_pos
  obtain ⟨k₂, hk₂⟩ := exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin hz_neg
  let k : ℕ := max k₁ k₂
  let Rpos : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF})
  let Rneg : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF⁻¹})
  have hpi_mem : ∀ (R : Subring F) (r : ℕ),
      (∀ p : PowerSeries K,
        algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ R) →
      algebraMap (LaurentSeries K) F (HahnSeries.single (r : ℤ) 1) ∈ R := fun R r hps ↦ by
    have hX : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ r : PowerSeries K) =
        HahnSeries.single (r : ℤ) 1 := by
      ext t
      by_cases ht : 0 ≤ t
      · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
        simp [Nat.cast_inj, eq_comm]
      · push Not at ht
        rw [ofPowerSeries_coeff_of_neg _ ht, HahnSeries.coeff_single_of_ne (by omega)]
    rw [← hX]; exact hps _
  let z' : F := algebraMap (LaurentSeries K) F (HahnSeries.single (k : ℤ) 1) * z
  have hz'_pos : IsIntegral Rpos z' := by
    have hsplit : z' =
        algebraMap (LaurentSeries K) F (HahnSeries.single (((k - k₁ : ℕ) : ℤ)) 1) *
          (algebraMap (LaurentSeries K) F (HahnSeries.single (k₁ : ℤ) 1) * z) := by
      simp only [z', ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul]
      have : ((k - k₁ : ℕ) : ℤ) + (k₁ : ℤ) = (k : ℤ) := by have := le_max_left k₁ k₂; omega
      rw [this]
    rw [hsplit]
    exact (isIntegral_algebraMap (x := (⟨_, hpi_mem Rpos (k - k₁)
      (fun p ↦ Subring.subset_closure (Or.inl ⟨p, rfl⟩))⟩ : Rpos))).mul hk₁
  have hz'_neg : IsIntegral Rneg (z' * (xF⁻¹) ^ m) := by
    have hsplit : z' * (xF⁻¹) ^ m =
        algebraMap (LaurentSeries K) F (HahnSeries.single (((k - k₂ : ℕ) : ℤ)) 1) *
          (algebraMap (LaurentSeries K) F (HahnSeries.single (k₂ : ℤ) 1) *
            (z * (xF⁻¹) ^ m)) := by
      simp only [z', ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul]
      have : ((k - k₂ : ℕ) : ℤ) + (k₂ : ℤ) = (k : ℤ) := by have := le_max_right k₁ k₂; omega
      rw [this]
    rw [hsplit]
    exact (isIntegral_algebraMap (x := (⟨_, hpi_mem Rneg (k - k₂)
      (fun p ↦ Subring.subset_closure (Or.inl ⟨p, rfl⟩))⟩ : Rneg))).mul hk₂
  obtain ⟨aAlg, bAlg, hbAlg, hz'div⟩ :=
    IsFractionRing.div_surjective (A := twistedChainAlg hE O hup huq he u₀ g) z'
  obtain ⟨ka, sa, ⟨ma, hsa⟩, ha_eq⟩ := aAlg.2
  obtain ⟨kb, sb, ⟨mb, hsb⟩, hb_eq⟩ := bAlg.2
  let K0 : ℕ := max ka kb
  let M0 : ℕ := max ma mb
  let sa' : Fin g → PowerSeries E := (PowerSeries.X : PowerSeries K) ^ (K0 - ka) • sa
  let sb' : Fin g → PowerSeries E := (PowerSeries.X : PowerSeries K) ^ (K0 - kb) • sb
  have hsa'M : sa' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0 :=
    Submodule.smul_mem _ _ (twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_left _ _) hsa)
  have hsb'M : sb' ∈ twistedChainSectionSpace hE O hup huq he u₀ g M0 :=
    Submodule.smul_mem _ _ (twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_right _ _) hsb)
  have hsmul_apply : ∀ (r : ℕ) (t : Fin g → PowerSeries E) (i : Fin g),
      (((PowerSeries.X : PowerSeries K) ^ r) • t) i =
        (PowerSeries.X : PowerSeries E) ^ r * t i := fun r t i ↦ by
    change PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ r) * t i = _
    rw [map_pow, PowerSeries.map_X]
  have hsb'_ne : ∀ i : Fin g, sb' i ≠ 0 := by
    intro i h0
    dsimp only [sb'] at h0
    rw [hsmul_apply] at h0
    have hsb0 : sb i = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have hsb_all : sb = 0 :=
      twistedChainRing_eq_zero_of_component_eq_zero hE O hup huq he u₀ ⟨mb, hsb⟩ hsb0
    have hbAlg0 : bAlg = 0 := Subtype.ext <| funext fun j ↦ by
      rw [hb_eq j, hsb_all, Pi.zero_apply, map_zero, mul_zero]; rfl
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hbAlg) hbAlg0
  have hbz'_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (sb' i) * twistedChainEval hE O hup huq he u₀ i z' =
        HahnSeries.ofPowerSeries ℤ E (sa' i) := by
    intro i
    have h1 : algebraMap (twistedChainAlg hE O hup huq he u₀ g) F bAlg * z' =
        algebraMap (twistedChainAlg hE O hup huq he u₀ g) F aAlg := by
      rw [← hz'div]
      have hb_neF : algebraMap (twistedChainAlg hE O hup huq he u₀ g) F bAlg ≠ 0 := fun h0 ↦
        (mem_nonZeroDivisors_iff_ne_zero.mp hbAlg)
          (IsFractionRing.injective (twistedChainAlg hE O hup huq he u₀ g) F (by rwa [map_zero]))
      exact mul_div_cancel₀ _ hb_neF
    have h2 := congrArg (twistedChainEval hE O hup huq he u₀ i) h1
    rw [map_mul, twistedChainEval_algebraMap, twistedChainEval_algebraMap, ha_eq i, hb_eq i] at h2
    have hX : ∀ (r : ℕ), HahnSeries.ofPowerSeries ℤ E (PowerSeries.X ^ r : PowerSeries E) =
        HahnSeries.single (r : ℤ) 1 := fun r ↦ by
      ext t
      by_cases ht : 0 ≤ t
      · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
        simp [Nat.cast_inj, eq_comm]
      · push Not at ht
        rw [ofPowerSeries_coeff_of_neg _ ht, HahnSeries.coeff_single_of_ne (by omega)]
    have hmulK0 := congrArg (fun u ↦ HahnSeries.single (K0 : ℤ) (1 : E) * u) h2
    have hidxb : (K0 : ℤ) + -(kb : ℤ) = ((K0 - kb : ℕ) : ℤ) := by
      have : kb ≤ K0 := le_max_right ka kb; omega
    have hidxa : (K0 : ℤ) + -(ka : ℤ) = ((K0 - ka : ℕ) : ℤ) := by
      have : ka ≤ K0 := le_max_left ka kb; omega
    have hleft : HahnSeries.single (K0 : ℤ) (1 : E) *
        (HahnSeries.single (-(kb : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ E (sb i) *
          twistedChainEval hE O hup huq he u₀ i z') =
        HahnSeries.ofPowerSeries ℤ E (sb' i) * twistedChainEval hE O hup huq he u₀ i z' := by
      dsimp only [sb']
      rw [hsmul_apply, map_mul (HahnSeries.ofPowerSeries ℤ E), hX]
      rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single, one_mul, hidxb]
    have hright : HahnSeries.single (K0 : ℤ) (1 : E) *
        (HahnSeries.single (-(ka : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ E (sa i)) =
        HahnSeries.ofPowerSeries ℤ E (sa' i) := by
      dsimp only [sa']
      rw [hsmul_apply, map_mul (HahnSeries.ofPowerSeries ℤ E), hX]
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, hidxa]
    rw [hleft, hright] at hmulK0; exact hmulK0
  have hPS_exists : ∀ i : Fin g, ∃ s : PowerSeries E,
      HahnSeries.ofPowerSeries ℤ E s = twistedChainEval hE O hup huq he u₀ i z' := by
    intro i
    have hmem_range : ∀ r ∈ Rpos, ∃ s : PowerSeries E,
        HahnSeries.ofPowerSeries ℤ E s = twistedChainEval hE O hup huq he u₀ i r := by
      intro r hr
      refine Subring.closure_induction (p := fun u _ ↦ ∃ s : PowerSeries E,
          HahnSeries.ofPowerSeries ℤ E s = twistedChainEval hE O hup huq he u₀ i u)
        ?_ ?_ ?_ ?_ ?_ ?_ hr
      · rintro u (⟨p, rfl⟩ | rfl)
        · exact ⟨PowerSeries.map (algebraMap K E) p, by
            rw [twistedChainEval_scalar, laurentMap_ofPowerSeries]⟩
        · exact ⟨xChain i, by rw [twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]⟩
      · exact ⟨0, by rw [map_zero, map_zero]⟩
      · exact ⟨1, by rw [map_one, map_one]⟩
      · rintro _ _ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        exact ⟨s₁ + s₂, by rw [map_add, map_add, hs₁, hs₂]⟩
      · rintro _ _ ⟨s, hs⟩
        exact ⟨-s, by rw [map_neg, map_neg, hs]⟩
      · rintro _ _ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        exact ⟨s₁ * s₂, by rw [map_mul, map_mul, hs₁, hs₂]⟩
    let φ : Rpos →+* PowerSeries E :=
      { toFun := fun r ↦ Classical.choose (hmem_range r.1 r.2)
        map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [Classical.choose_spec (hmem_range (1 : Rpos).1 (1 : Rpos).2), map_one]
          exact map_one _)
        map_mul' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [map_mul, Classical.choose_spec (hmem_range (a * b).1 (a * b).2),
            Classical.choose_spec (hmem_range a.1 a.2),
            Classical.choose_spec (hmem_range b.1 b.2)]
          exact map_mul _ a.1 b.1)
        map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [Classical.choose_spec (hmem_range (0 : Rpos).1 (0 : Rpos).2), map_zero]
          exact map_zero _)
        map_add' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [map_add, Classical.choose_spec (hmem_range (a + b).1 (a + b).2),
            Classical.choose_spec (hmem_range a.1 a.2),
            Classical.choose_spec (hmem_range b.1 b.2)]
          exact map_add _ a.1 b.1) }
    obtain ⟨P, hPmon, hPeval⟩ := hz'_pos
    refine mem_range_ofPowerSeries_of_isIntegral (P := P.map φ) (hPmon.map φ) ?_
    have hmap := congrArg (twistedChainEval hE O hup huq he u₀ i) hPeval
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    rw [Polynomial.eval₂_map]
    have hcomp : (HahnSeries.ofPowerSeries ℤ E).comp φ =
        (twistedChainEval hE O hup huq he u₀ i).comp Rpos.subtype :=
      RingHom.ext fun r ↦ Classical.choose_spec (hmem_range r.1 r.2)
    rw [hcomp]; exact hmap
  let s : Fin g → PowerSeries E := fun i ↦ Classical.choose (hPS_exists i)
  have hs_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (s i) = twistedChainEval hE O hup huq he u₀ i z' :=
    fun i ↦ Classical.choose_spec (hPS_exists i)
  have hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i := fun i ↦
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_mul, hs_eval i, hbz'_eval i])
  have hs_mem : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m :=
    ⟨fun i n v hsn0 ↦
      ⟨fun hvO ↦ hvO ▸ twisted_pole_at_O hE O hup huq he u₀ hfE_ord hx_mem hx_const hsa'M hsb'M
          hsb'_ne hs_eval hsb_mul_s hx_ne hz'_neg i n hsn0,
       fun hvO hvp hvq ↦ twisted_reg_away_from_O hE O hup huq he u₀ hx_mem hsa'M hsb'M hsb'_ne
          hs_eval hsb_mul_s hz'_pos i n v hvO hvp hvq⟩,
     fun i hi ↦ twisted_node_glue hE O hup huq he u₀ hx_mem hsa'M hsb'M hsb'_ne
        hs_eval hsb_mul_s hz'_pos i hi⟩
  have hz'_eq : z' = algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
      (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m, hs_mem⟩⟩) := by
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply, hs_eval ⟨0, hg⟩]
  have hz_eq : z = HahnSeries.single (-(k : ℤ)) (1 : K) •
      algebraMap (twistedChainAlg hE O hup huq he u₀ g) F
        (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m, hs_mem⟩⟩) := by
    rw [← hz'_eq, Algebra.smul_def]
    simp only [z']
    rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul, neg_add_cancel]
    have h1 : HahnSeries.single (0 : ℤ) (1 : K) = 1 := rfl
    rw [h1, map_one, one_mul]
  rw [hz_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs_mem, rfl⟩)

/-- **Exact identification of Riemann–Roch spaces on `twistedChainField e u₀ g`**:
`riemannRochSpace (m • poles xF') = twistedChainSectionSubspace e u₀ g m` for every `m ≥ 1`. -/
theorem riemannRochSpace_nsmul_poles_eq_twistedChainSectionSubspace
    (hgE : TauCeti.genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} [NeZero g] (hm : 1 ≤ m)
    {fE : E}
    (hfE_mem : fE ∈ TauCeti.riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_const₁ : ∀ i : Fin g, PowerSeries.constantCoeff (xChain₁ i) = fE) :
    let hFF := isFunctionField_twistedChainField hE O hup huq hgE hOp hOq hpq he u₀
      hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁
    TauCeti.riemannRochSpace
        (m • twistedChainPolesDivisor hE O hup huq he u₀ hFF.2.2 hx_mem₁ hFF.1.ne_zero) =
      twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m := by
  intro hFF
  have hFF₁ := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁
  have hsub₁ : chainSectionSubspace hE O hup huq le_rfl (g := g) m ≤
      TauCeti.riemannRochSpace
        (m • TauCeti.Divisor.poles hFF₁.2.2
          (Units.mk0
            (algebraMap (chainAlg hE O hup huq le_rfl g) _
              (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩))
            hFF₁.1.ne_zero)) :=
    chainSectionSubspace_le_riemannRochSpace hE O hup huq hgE hOp hOq hpq le_rfl
      hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁ m
  have hspan :=
    (finrank_twistedChainSectionSubspace hE O hup huq hgE hOp hOq hpq he u₀ (g := g) hm).2
  exact le_antisymm
    (riemannRochSpace_le_twistedChainSectionSubspace hE O hup huq he u₀ hFF.2.2
      hfE_ord hx_mem₁ hx_const₁ hFF.1.ne_zero m)
    (twistedChainSectionSubspace_le_riemannRochSpace hE O hup huq he u₀ hFF₁.2.2 hFF.2.2
      hx_mem₁ hFF₁.1.ne_zero hFF.1.ne_zero hsub₁ hspan)

/-- **Exact pole degree and genus formula for `twistedChainField e u₀ g`**:
`Divisor.degree (poles xF') = ellipticPoleDegree K * g` and
`genus (LaurentSeries K) (twistedChainField e u₀ g) = g`. -/
theorem degree_poles_and_genus_twistedChainField
    (hgE : TauCeti.genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ TauCeti.riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_const₁ : ∀ i : Fin g, PowerSeries.constantCoeff (xChain₁ i) = fE) :
    let hFF := isFunctionField_twistedChainField hE O hup huq hgE hOp hOq hpq he u₀
      hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁
    TauCeti.Divisor.degree
        (twistedChainPolesDivisor hE O hup huq he u₀ hFF.2.2 hx_mem₁ hFF.1.ne_zero) =
        ((ellipticPoleDegree K * g : ℕ) : ℤ) ∧
      TauCeti.genus (LaurentSeries K)
        (twistedChainField hE O hup huq he u₀ g) = g := by
  intro hFF
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let B := twistedChainPolesDivisor hE O hup huq he u₀ hFF.2.2 hx_mem₁ hFF.1.ne_zero
  have hhex : IsIntegrallyClosedIn (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g) :=
    isIntegrallyClosedIn_twistedChainField hE O hup huq he u₀
  have hdegB_pos : 0 < TauCeti.Divisor.degree B := by
    let xR' : twistedChainRing hE O hup huq he u₀ g :=
      ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
        ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩
    let xF' : twistedChainField hE O hup huq he u₀ g :=
      algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
        (twistedChainRingToAlg hE O hup huq he u₀ g xR')
    have hdeg_eq : TauCeti.Divisor.degree B =
        Module.finrank (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
      TauCeti.Divisor.degree_poles hFF.2.2 (Units.mk0 xF' hFF.1.ne_zero) hFF.1
    have _ : FiniteDimensional (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
      hFF.2.1
    rw [hdeg_eq]; exact_mod_cast Module.finrank_pos
  obtain ⟨c, hc⟩ :=
    TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hFF.2.2 hhex
  let m : ℕ := max 1 c.toNat
  have hm1 : 1 ≤ m := le_max_left 1 c.toNat
  have hdeg_m : c ≤ TauCeti.Divisor.degree (m • B) := by
    rw [map_nsmul, nsmul_eq_mul]
    have hm_c : c ≤ (m : ℤ) :=
      le_trans (Int.self_le_toNat c) (by exact_mod_cast le_max_right 1 c.toNat)
    nlinarith
  have hdeg_m1 : c ≤ TauCeti.Divisor.degree ((m + 1) • B) := by
    rw [map_nsmul, nsmul_eq_mul]
    have hm_c : c ≤ ((m + 1 : ℕ) : ℤ) :=
      le_trans (Int.self_le_toNat c)
        (by exact_mod_cast (le_max_right 1 c.toNat).trans (Nat.le_succ m))
    nlinarith
  have hrr_m := hc (m • B) hdeg_m
  have hrr_m1 := hc ((m + 1) • B) hdeg_m1
  have hdim_eq : ∀ k : ℕ, 1 ≤ k →
      ((k • B).dim : ℤ) = (ellipticPoleDegree K : ℤ) * (k : ℤ) * (g : ℤ) + 1 - (g : ℤ) := by
    intro k hk
    rw [TauCeti.Divisor.dim_def,
      riemannRochSpace_nsmul_poles_eq_twistedChainSectionSubspace hE O hup huq
        hgE hOp hOq hpq he u₀ hk hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁,
      (finrank_twistedChainSectionSubspace hE O hup huq hgE hOp hOq hpq he u₀ (g := g) hk).1]
    have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
    have hmul1 : 4 ≤ ellipticPoleDegree K * k :=
      hd0.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul2 : 4 * g ≤ ellipticPoleDegree K * k * g := Nat.mul_le_mul_right g hmul1
    have hge : g ≤ ellipticPoleDegree K * k * g + 1 := by omega
    rw [Int.ofNat_sub hge]; push_cast; ring
  rw [hdim_eq m hm1, map_nsmul, nsmul_eq_mul] at hrr_m
  rw [hdim_eq (m + 1) (by omega), map_nsmul, nsmul_eq_mul] at hrr_m1
  have hdegB : TauCeti.Divisor.degree B =
      ((ellipticPoleDegree K * g : ℕ) : ℤ) := by
    push_cast at hrr_m1 ⊢; linarith
  have hgenus : TauCeti.genus (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g) = g := by
    rw [hdegB] at hrr_m; push_cast at hrr_m
    have : (TauCeti.genus (LaurentSeries K)
        (twistedChainField hE O hup huq he u₀ g) : ℤ) = (g : ℤ) := by
      linarith
    exact_mod_cast this
  exact ⟨hdegB, hgenus⟩

/-- **Genus of `twistedChainField e u₀ g`**: equals `g` for every `e ≥ 1`, `u₀`, `g ≥ 1`. -/
theorem genus_twistedChainField (hgE : TauCeti.genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g] :
    TauCeti.genus (LaurentSeries K)
      (twistedChainField hE O hup huq he u₀ g) = g := by
  obtain ⟨fE, hfE_mem, hfE_ord, hfE_p, hfE_q⟩ :=
    exists_elliptic_base_function hE hgE hOp hOq hpq
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, TauCeti.Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  have hfE_p1 : 1 ≤ p.ord fE := by omega
  have hfE_q1 : 1 ≤ q.ord fE := by omega
  have hspec : (fun _ : Fin g ↦ fE) ∈ chainSpecialSpace hE O hup huq g 1 := by
    refine ⟨fun _ ↦ by simpa using hfE_mem, fun i hi ↦ ?_⟩
    have hq0 :=
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega : (0 : ℤ) < q.ord fE)
    have hp0 :=
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega : (0 : ℤ) < p.ord fE)
    rw [hq0, hp0]
  obtain ⟨xChain₁, hx_mem₁, hx_const₁⟩ :=
    exists_chainSection_lift hE O hup huq hgE hOp hOq hpq le_rfl (by omega : 1 ≤ 1) hspec
  exact (degree_poles_and_genus_twistedChainField hE O hup huq hgE hOp hOq hpq he u₀
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁).2

/-- **Linear disjointness of `chainField 1 g` and `LaurentSeries K` over `laurentSubst he u₀`**
inside `twistedChainField e u₀ g`: if `c : Fin k → LaurentSeries K` is linearly independent over
the image of `laurentSubst he u₀` and `∑ r, algebraMap L' F' (c r) * ι (a r) = 0`, then
`a r = 0` for all `r`. -/
theorem linearDisjoint_chainField_twisted (hgE : TauCeti.genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    {k : ℕ} {c : Fin k → LaurentSeries K}
    (hc : ∀ l : Fin k → LaurentSeries K,
      (∑ r : Fin k, laurentSubst he u₀ (l r) * c r = 0) → ∀ r, l r = 0)
    {a : Fin k → chainField hE O hup huq le_rfl g}
    (ha : ∑ r : Fin k, algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) (c r) *
      chainFieldBaseChange hE O hup huq he u₀ (g := g) (a r) = 0) :
    ∀ r : Fin k, a r = 0 := by
  classical
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  obtain ⟨fE, hfE_mem, hfE_ord, hfE_p, hfE_q⟩ :=
    exists_elliptic_base_function hE hgE hOp hOq hpq
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, TauCeti.Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  have hfE_p1 : 1 ≤ p.ord fE := by omega
  have hfE_q1 : 1 ≤ q.ord fE := by omega
  have hspec : (fun _ : Fin g ↦ fE) ∈ chainSpecialSpace hE O hup huq g 1 := by
    refine ⟨fun _ ↦ by simpa using hfE_mem, fun i hi ↦ ?_⟩
    rw [coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega : (0 : ℤ) < q.ord fE),
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega : (0 : ℤ) < p.ord fE)]
  obtain ⟨xChain₁, hx_mem₁, hx_const₁⟩ :=
    exists_chainSection_lift hE O hup huq hgE hOp hOq hpq le_rfl (by omega : 1 ≤ 1) hspec
  let xF₁ : chainField hE O hup huq le_rfl g :=
    algebraMap (chainAlg hE O hup huq le_rfl g) _
      (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩)
  let xAlg' : twistedChainAlg hE O hup huq he u₀ g :=
    twistedChainRingToAlg hE O hup huq he u₀ g
      ⟨fun i ↦ substUnitPow he u₀ (xChain₁ i),
        ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩
  let xF' : twistedChainField hE O hup huq he u₀ g :=
    algebraMap (twistedChainAlg hE O hup huq he u₀ g) _ xAlg'
  let ι := chainFieldBaseChange hE O hup huq he u₀ (g := g)
  have hxF_eq : ι xF₁ = xF' := by
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
      laurentSubst_ofPowerSeries, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
  have hFF₁ := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁
  have hFF' := isFunctionField_twistedChainField hE O hup huq hgE hOp hOq hpq he u₀
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁
  have hdeg₁ := (degree_poles_and_genus_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁).1
  have hdeg' := (degree_poles_and_genus_twistedChainField hE O hup huq hgE hOp hOq hpq he u₀
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁).1
  have hfr₁ : Module.finrank (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) =
      ellipticPoleDegree K * g := by
    have h1 := TauCeti.Divisor.degree_poles hFF₁.2.2
      (Units.mk0 xF₁ hFF₁.1.ne_zero) hFF₁.1
    rw [chainPolesDivisor_def] at hdeg₁
    have h2 : (Module.finrank (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) : ℤ) =
        ((ellipticPoleDegree K * g : ℕ) : ℤ) := h1.symm.trans hdeg₁
    exact_mod_cast h2
  have hfr' : Module.finrank (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) =
      ellipticPoleDegree K * g := by
    have h1 := TauCeti.Divisor.degree_poles hFF'.2.2
      (Units.mk0 xF' hFF'.1.ne_zero) hFF'.1
    rw [twistedChainPolesDivisor_def] at hdeg'
    have h2 : (Module.finrank (LaurentSeries K)⟮xF'⟯
        (twistedChainField hE O hup huq he u₀ g) : ℤ) =
        ((ellipticPoleDegree K * g : ℕ) : ℤ) := h1.symm.trans hdeg'
    exact_mod_cast h2
  have _ : FiniteDimensional (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) := hFF₁.2.1
  have _ : FiniteDimensional (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
    hFF'.2.1
  let d : ℕ := ellipticPoleDegree K * g
  let B₁ : Module.Basis (Fin d) (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) :=
    Module.finBasisOfFinrankEq _ _ hfr₁
  have hι_rat : ∀ q : (LaurentSeries K)⟮xF₁⟯, ι q.1 ∈ (LaurentSeries K)⟮xF'⟯ := by
    intro q
    let Tsub : Subfield (chainField hE O hup huq le_rfl g) :=
      ((LaurentSeries K)⟮xF'⟯).toSubfield.comap ι
    have hle : ((LaurentSeries K)⟮xF₁⟯).toSubfield ≤ Tsub := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨s, rfl⟩ | rfl)
      · change ι (algebraMap (LaurentSeries K) _ s) ∈ (LaurentSeries K)⟮xF'⟯
        rw [chainFieldBaseChange_scalar]; exact IntermediateField.algebraMap_mem _ _
      · change ι xF₁ ∈ (LaurentSeries K)⟮xF'⟯
        rw [hxF_eq]; exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle q.2
  -- `fun j ↦ ι (B₁ j)` spans `F'` over `L'⟮xF'⟯`, hence is linearly independent by `hfr'`.
  let S : Submodule (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
    Submodule.span (LaurentSeries K)⟮xF'⟯ (Set.range fun j : Fin d ↦ ι (B₁ j))
  have hι_mem_S : ∀ z : chainField hE O hup huq le_rfl g, ι z ∈ S := by
    intro z; rw [← B₁.sum_repr z, map_sum]
    refine Submodule.sum_mem S fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    let cj : (LaurentSeries K)⟮xF'⟯ := ⟨ι (B₁.repr z j).1, hι_rat (B₁.repr z j)⟩
    exact Submodule.smul_mem S cj (Submodule.subset_span ⟨j, rfl⟩)
  have hS_top : S = ⊤ := by
    have hmul_S : ∀ {u v}, u ∈ S → v ∈ S → u * v ∈ S := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j₁, rfl⟩ := hx
        induction hv using Submodule.span_induction with
        | mem y hy => obtain ⟨j₂, rfl⟩ := hy; rw [← map_mul]; exact hι_mem_S _
        | zero => rw [mul_zero]; exact S.zero_mem
        | add _ _ _ _ h1 h2 => rw [mul_add]; exact S.add_mem h1 h2
        | smul r _ _ h1 => rw [mul_smul_comm]; exact S.smul_mem r h1
      | zero => rw [zero_mul]; exact S.zero_mem
      | add _ _ _ _ h1 h2 => rw [add_mul]; exact S.add_mem h1 h2
      | smul r _ _ h1 => rw [smul_mul_assoc]; exact S.smul_mem r h1
    let SA : Subalgebra (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
      { carrier := S
        mul_mem' := fun hu hv ↦ hmul_S hu hv
        one_mem' := by simpa using hι_mem_S 1
        add_mem' := fun hu hv ↦ S.add_mem hu hv
        zero_mem' := S.zero_mem
        algebraMap_mem' := fun r ↦ by
          have h1 : (1 : twistedChainField hE O hup huq he u₀ g) ∈ S := by
            simpa using hι_mem_S 1
          simpa [Algebra.algebraMap_eq_smul_one] using S.smul_mem r h1 }
    have hSA_fin : FiniteDimensional (LaurentSeries K)⟮xF'⟯ SA :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have hSA_inv : ∀ {z : twistedChainField hE O hup huq he u₀ g}, z ∈ SA → z ≠ 0 → z⁻¹ ∈ SA := by
      intro z hz hz0
      have hint' : IsIntegral (LaurentSeries K)⟮xF'⟯ z :=
        (Algebra.IsIntegral.isIntegral (R := (LaurentSeries K)⟮xF'⟯) (⟨z, hz⟩ : SA)).map SA.val
      let P := minpoly (LaurentSeries K)⟮xF'⟯ z
      have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint' hz0
      let Q : Polynomial (LaurentSeries K)⟮xF'⟯ := -Polynomial.C (P.coeff 0)⁻¹ * P.divX
      have hQeq : z⁻¹ = Polynomial.aeval z Q := by
        have h1 := congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add P).symm
        rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
        refine inv_eq_of_mul_eq_one_right ?_
        simp only [Q, map_mul, map_neg, Polynomial.aeval_C]
        have h3 : z * Polynomial.aeval z P.divX = -(algebraMap _ _ (P.coeff 0)) := by
          linear_combination -h1
        calc _ = -(algebraMap _ _ (P.coeff 0)⁻¹) * (z * Polynomial.aeval z P.divX) := by ring
          _ = -(algebraMap _ _ (P.coeff 0)⁻¹) * -(algebraMap _ _ (P.coeff 0)) := by rw [h3]
          _ = algebraMap _ _ ((P.coeff 0)⁻¹ * P.coeff 0) := by rw [neg_mul_neg, map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hP0, map_one]
      rw [hQeq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact SA.sum_mem fun j _ ↦ SA.mul_mem (SA.algebraMap_mem _) (SA.pow_mem hz j)
    have hL_in_SA : ∀ s : LaurentSeries K,
        algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) s ∈ SA := fun s ↦
      SA.algebraMap_mem ⟨algebraMap (LaurentSeries K) _ s, IntermediateField.algebraMap_mem _ s⟩
    have hAlg_in_SA : ∀ t : twistedChainAlg hE O hup huq he u₀ g,
        algebraMap (twistedChainAlg hE O hup huq he u₀ g) _ t ∈ SA := by
      intro t
      obtain ⟨kt, st, ⟨mt, hst⟩, hfeq⟩ := t.2
      let m' := max 1 mt
      have hst' : st ∈ twistedChainSectionSpace hE O hup huq he u₀ g m' :=
        twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_right 1 mt) hst
      have hsub_span := (finrank_twistedChainSectionSubspace hE O hup huq hgE hOp hOq hpq he u₀
        (g := g) (le_max_left 1 mt)).2
      have hst_in_sub : algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨st, ⟨m', hst'⟩⟩) ∈
          twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m' :=
        Submodule.subset_span ⟨st, hst', rfl⟩
      rw [hsub_span] at hst_in_sub
      have hst_in_SA : algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨st, ⟨m', hst'⟩⟩) ∈ SA :=
        Submodule.span_induction (p := fun u _ ↦ u ∈ SA)
          (fun w hw ↦ by obtain ⟨y, _, rfl⟩ := hw; exact hι_mem_S y)
          SA.zero_mem
          (fun _ _ _ _ h1 h2 ↦ SA.add_mem h1 h2)
          (fun s _ _ h1 ↦ by rw [Algebra.smul_def]; exact SA.mul_mem (hL_in_SA s) h1)
          hst_in_sub
      have ht_eq : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
            (twistedChainField hE O hup huq he u₀ g) t =
          algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
              (HahnSeries.single (-(kt : ℤ)) (1 : K)) *
            algebraMap (twistedChainAlg hE O hup huq he u₀ g)
              (twistedChainField hE O hup huq he u₀ g)
              (twistedChainRingToAlg hE O hup huq he u₀ g ⟨st, ⟨m', hst'⟩⟩) := by
        apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
        rw [map_mul, twistedChainEval_scalar, twistedChainEval_algebraMap,
          twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply, laurentMap_single, map_one]
        exact hfeq ⟨0, hg⟩
      rw [ht_eq]; exact SA.mul_mem (hL_in_SA _) hst_in_SA
    rw [eq_top_iff]; intro z _
    obtain ⟨⟨t₁, t₂⟩, hz⟩ :=
      IsLocalization.surj (nonZeroDivisors (twistedChainAlg hE O hup huq he u₀ g)) z
    have ht₂_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
        (twistedChainField hE O hup huq he u₀ g)
        (t₂ : twistedChainAlg hE O hup huq he u₀ g) ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero t₂.2
        (IsFractionRing.injective (twistedChainAlg hE O hup huq he u₀ g) _
          (h0.trans (map_zero _).symm))
    have hzeq : z = algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g) t₁ *
        (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g)
          (t₂ : twistedChainAlg hE O hup huq he u₀ g))⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ ht₂_ne).mpr hz
    rw [hzeq]
    exact SA.mul_mem (hAlg_in_SA t₁) (hSA_inv (hAlg_in_SA t₂) ht₂_ne)
  have hli' : LinearIndependent (LaurentSeries K)⟮xF'⟯ (fun j : Fin d ↦ ι (B₁ j)) := by
    let φ : (Fin d → (LaurentSeries K)⟮xF'⟯) →ₗ[(LaurentSeries K)⟮xF'⟯]
        twistedChainField hE O hup huq he u₀ g :=
      Fintype.linearCombination (LaurentSeries K)⟮xF'⟯ (fun j : Fin d ↦ ι (B₁ j))
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hS_top
    have hfin_eq : Module.finrank (LaurentSeries K)⟮xF'⟯ (Fin d → (LaurentSeries K)⟮xF'⟯) =
        Module.finrank (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) := by
      rw [Module.finrank_fin_fun, hfr']
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj
    exact Fintype.linearIndependent_iff.mpr fun c hc ↦ congrFun (hinj (hc.trans (map_zero φ).symm))
  -- Express each `a r` in the basis `B₁`, extract coordinates, and use transcendence of `xF'`.
  have hcoord0 : ∀ (j : Fin d),
      ∑ r : Fin k, algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) (c r) *
        ι (B₁.repr (a r) j).1 = 0 := by
    intro j
    have hlin : ∑ j' : Fin d,
        (⟨∑ r : Fin k,
            algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) (c r) *
              ι (B₁.repr (a r) j').1,
          IntermediateField.sum_mem _ fun r _ ↦
            IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
              (hι_rat (B₁.repr (a r) j'))⟩ : (LaurentSeries K)⟮xF'⟯) • ι (B₁ j') = 0 := by
      have hcalc : ∑ j' : Fin d,
          (∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) * ι (B₁.repr (a r) j').1) *
            ι (B₁ j') =
          ∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) * ι (a r) := by
        calc _ = ∑ j' : Fin d, ∑ r : Fin k,
              algebraMap (LaurentSeries K) _ (c r) * (ι (B₁.repr (a r) j').1 * ι (B₁ j')) := by
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) *
                ∑ j' : Fin d, ι (B₁.repr (a r) j').1 * ι (B₁ j') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
          _ = _ := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              congr 1; conv_rhs => rw [← B₁.sum_repr (a r)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun j' _ ↦ by rw [Algebra.smul_def, map_mul]; rfl
      exact hcalc.trans ha
    have := Fintype.linearIndependent_iff.mp hli' _ hlin j
    exact congrArg Subtype.val this
  -- For each `j`, clear denominators of `(B₁.repr (a r) j).1 ∈ L⟮xF₁⟯` and match `xF'` powers.
  have hrat_frac : ∀ q : (LaurentSeries K)⟮xF₁⟯,
      ∃ P Q : Polynomial (LaurentSeries K), Q ≠ 0 ∧
        q.1 * Polynomial.aeval xF₁ Q = Polynomial.aeval xF₁ P := by
    intro q
    let Sfrac : Subfield (chainField hE O hup huq le_rfl g) :=
      { carrier := { w | ∃ P Q : Polynomial (LaurentSeries K), Q ≠ 0 ∧
            w * Polynomial.aeval xF₁ Q = Polynomial.aeval xF₁ P }
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
          exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by
            rw [map_mul, map_mul]; linear_combination
              (Polynomial.aeval xF₁ P₂) * h₁ + (_ * Polynomial.aeval xF₁ Q₁) * h₂⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
          exact ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by
            rw [map_add, map_mul, map_mul, map_mul]
            linear_combination (Polynomial.aeval xF₁ Q₂) * h₁ + (Polynomial.aeval xF₁ Q₁) * h₂⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro _ ⟨P, Q, hQ, h⟩
          exact ⟨-P, Q, hQ, by rw [map_neg, neg_mul, h]⟩
        inv_mem' := by
          rintro w ⟨P, Q, hQ, h⟩
          by_cases hw : w = 0
          · subst hw; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hP : P ≠ 0 := by
              intro hP0; subst hP0; rw [map_zero] at h
              have hQev : Polynomial.aeval xF₁ Q ≠ 0 := fun h0 ↦ hFF₁.1 ⟨Q, hQ, h0⟩
              exact mul_ne_zero hw hQev h
            exact ⟨Q, P, hP, by
              have hPev : Polynomial.aeval xF₁ P ≠ 0 := fun h0 ↦ hFF₁.1 ⟨P, hP, h0⟩
              rw [← h, inv_mul_cancel_left₀ hw]⟩ }
    have hle : ((LaurentSeries K)⟮xF₁⟯).toSubfield ≤ Sfrac := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨s, rfl⟩ | rfl)
      · exact ⟨Polynomial.C s, 1, one_ne_zero, by simp⟩
      · exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    exact hle q.2
  have hrepr0 : ∀ (j : Fin d) (r : Fin k), B₁.repr (a r) j = 0 := by
    intro j
    let P_j : Fin k → Polynomial (LaurentSeries K) := fun r ↦
      Classical.choose (hrat_frac (B₁.repr (a r) j))
    let Q_j : Fin k → Polynomial (LaurentSeries K) := fun r ↦
      Classical.choose (Classical.choose_spec (hrat_frac (B₁.repr (a r) j)))
    have hQ_ne : ∀ r : Fin k, Q_j r ≠ 0 := fun r ↦
      (Classical.choose_spec (Classical.choose_spec (hrat_frac (B₁.repr (a r) j)))).1
    have hPQ_eq : ∀ r : Fin k,
        (B₁.repr (a r) j).1 * Polynomial.aeval xF₁ (Q_j r) = Polynomial.aeval xF₁ (P_j r) :=
      fun r ↦ (Classical.choose_spec (Classical.choose_spec (hrat_frac (B₁.repr (a r) j)))).2
    let Qall : Polynomial (LaurentSeries K) := ∏ r : Fin k, Q_j r
    let Num : Fin k → Polynomial (LaurentSeries K) := fun r ↦
      P_j r * ∏ r' ∈ Finset.univ.erase r, Q_j r'
    have hNum_eq : ∀ r : Fin k,
        (B₁.repr (a r) j).1 * Polynomial.aeval xF₁ Qall = Polynomial.aeval xF₁ (Num r) := by
      intro r
      have hprod : Qall = Q_j r * ∏ r' ∈ Finset.univ.erase r, Q_j r' :=
        (Finset.mul_prod_erase Finset.univ Q_j (Finset.mem_univ r)).symm
      rw [hprod, map_mul, ← mul_assoc, hPQ_eq r, ← map_mul]
    have hι_aeval : ∀ R : Polynomial (LaurentSeries K),
        ι (Polynomial.aeval xF₁ R) =
          Polynomial.aeval xF' (R.map (laurentSubst he u₀)) := fun R ↦ by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂,
        hxF_eq]
      congr 1; ext s; exact chainFieldBaseChange_scalar hE O hup huq he u₀ s
    let Comb : Polynomial (LaurentSeries K) :=
      ∑ r : Fin k, Polynomial.C (c r) * (Num r).map (laurentSubst he u₀)
    have hComb_eval : Polynomial.aeval xF' Comb = 0 := by
      simp only [Comb, map_sum, map_mul, Polynomial.aeval_C]
      calc ∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) *
              Polynomial.aeval xF' ((Num r).map (laurentSubst he u₀))
          = ∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) *
              ι ((B₁.repr (a r) j).1 * Polynomial.aeval xF₁ Qall) := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hNum_eq r, hι_aeval]
        _ = (∑ r : Fin k, algebraMap (LaurentSeries K) _ (c r) * ι (B₁.repr (a r) j).1) *
              ι (Polynomial.aeval xF₁ Qall) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by rw [map_mul]; ring
        _ = 0 := by rw [hcoord0 j, zero_mul]
    have hComb0 : Comb = 0 := by
      by_contra hne; exact hFF'.1 ⟨Comb, hne, hComb_eval⟩
    have hNum0 : ∀ r : Fin k, Num r = 0 := by
      intro r
      refine AddMonoidAlgebra.ext (Finsupp.ext fun t ↦ ?_)
      rw [Polynomial.coeff_zero]
      have hct : Polynomial.lcoeff (LaurentSeries K) t Comb = 0 := by
        rw [hComb0, map_zero]
      simp only [Comb, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_map] at hct
      have hcomm : ∑ r' : Fin k, laurentSubst he u₀ ((Num r').coeff t) * c r' = 0 := by
        simpa [mul_comm] using hct
      exact hc (fun r' ↦ (Num r').coeff t) hcomm r
    intro r
    apply Subtype.ext
    have hQall_ne : Polynomial.aeval xF₁ Qall ≠ 0 := fun h0 ↦
      hFF₁.1 ⟨Qall, Finset.prod_ne_zero_iff.mpr fun r' _ ↦ hQ_ne r', h0⟩
    have hmul0 := hNum_eq r
    rw [hNum0 r, map_zero] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_right hQall_ne
  intro r
  rw [← B₁.sum_repr (a r)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hrepr0 j r, zero_smul]

end TwistedRiemannRochAndGenus

end PaperLib.AlgebraicGeometry
