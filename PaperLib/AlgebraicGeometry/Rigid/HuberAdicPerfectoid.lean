module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalIdealPoint
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
public import TauCeti.RingTheory.Perfectoid.UniformTilt.CharP
public import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair

/-!
# Huber Pairs, Adic Tilting Maps, Classical-Adic Comparison, and Fargues–Fontaine Quotients

Develops the geometric comparison layer over `TauCeti` Huber pairs, adic spaces, analytic tilts,
and the adic Fargues–Fontaine curve, proved under standard Lean axioms:

1. **Scholze's sharp pullback of continuous valuations (`tiltValuation`, `contTilt`)**:
   - For any complete Hausdorff uniform Tate ring `B` in which `(p : B)` is topologically nilpotent
     and any continuous valuation `v : Valuation B Γ₀`, pulls `v` back along the non-additive sharp
     monoid map `x ↦ x♯ = coeff p B 0 x` to construct a genuine continuous valuation
     `tiltValuation p hv : Valuation (uniformTilt p B) Γ₀`, establishing the ultrametric triangle
     inequality via local constancy of continuous valuations on nonzero limits of
     `(x⁽ᵐ⁾ + y⁽ᵐ⁾)^{p^m}`.
   - Descends `tiltValuation` to the continuous valuation spectrum map
     `contTilt p B : ↥(cont B) → ↥(cont (uniformTilt p B))`, proving exact valuative-relation
     characterization, continuity, and specialization monotonicity.
2. **Adic spectrum tilting, rational-subset preimages, functoriality, and char-`p` homeomorphism
   (`spaTilt`, `preimage_spaTilt_spaBasicOpen`, `spaTilt_spaComap`, `spaTiltHomeomorphOfCharP`)**:
   - Restricts `contTilt` to `spaTilt p P : ↥(spa P.plus) → ↥(spa (P.tilt (p := p)).plus)` for any
     Huber pair `P : Pair B` with Tate tilt, proving Scholze's rational-subset preimage identity
     `spaTilt⁻¹(R(T/s)) = R(T♯ / s♯)`, contravariant naturality along Huber-pair morphisms
     `Hom.tilt`, and that `spaTilt p P` is a homeomorphism whenever `CharP B p`.
3. **Perfectoid tilt permanence, classical-to-adic embedding, Fargues–Fontaine universal descent,
   and `ℂ_[p]` vs `ℚ_[p]` separation**:
   - Establishes unconditional `IsTateRing` and `IsPerfectoidTateRing` permanence on
     `uniformTilt p B` from `IsPerfectoidTateRing p B` via compatible pseudouniformizer roots.
   - Packages sheafy Huber pairs as bundled `TauCeti.AdicSpace` objects (`affinoidAdicSpace`),
     exposes Huber's classical-point embedding `classicalPointsToSpa`, derives the universal
     Frobenius-invariant morphism equivalence `farguesFontaineAdicHomEquiv` for the adic
     Fargues–Fontaine curve `𝒳 = 𝒴 / φ^ℤ`, and separates `ℂ_[p]` from `ℚ_[p]`.

## Main declarations

* `PaperLib.AlgebraicGeometry.AdicSpace.tiltValuation`,
  `PaperLib.AlgebraicGeometry.AdicSpace.isContinuous_tiltValuation`,
  `PaperLib.AlgebraicGeometry.AdicSpace.contTilt`,
  `PaperLib.AlgebraicGeometry.AdicSpace.continuous_contTilt`
* `PaperLib.AlgebraicGeometry.AdicSpace.spaTilt`,
  `PaperLib.AlgebraicGeometry.AdicSpace.continuous_spaTilt`,
  `PaperLib.AlgebraicGeometry.AdicSpace.preimage_spaTilt_spaBasicOpen`,
  `PaperLib.AlgebraicGeometry.AdicSpace.spaTilt_spaComap`,
  `PaperLib.AlgebraicGeometry.AdicSpace.spaTiltHomeomorphOfCharP`
* `PaperLib.AlgebraicGeometry.AdicSpace.isTateRing_uniformTilt_of_perfectoid`,
  `PaperLib.AlgebraicGeometry.AdicSpace.isPerfectoidTateRing_uniformTilt_of_perfectoid`,
  `PaperLib.AlgebraicGeometry.AdicSpace.affinoidAdicSpace`,
  `PaperLib.AlgebraicGeometry.AdicSpace.classicalPointsToSpa`,
  `PaperLib.AlgebraicGeometry.AdicSpace.farguesFontaineAdicHomEquiv`,
  `PaperLib.AlgebraicGeometry.AdicSpace.padicComplex_perfectoid_tilt_and_padic_separation`
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid

namespace PaperLib.AlgebraicGeometry.AdicSpace

universe u v

/-! ### 1. Sharp Pullback of Continuous Valuations to the Analytic Tilt -/

section TiltValuation

variable (p : ℕ) [hp : Fact p.Prime]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))]

private theorem vpow_coeff_le_max {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation B Γ₀) (x y : uniformTilt p B) (m : ℕ) :
    v ((uniformTilt.coeff p B m x + uniformTilt.coeff p B m y) ^ p ^ m) ≤
      max (v (uniformTilt.coeff p B 0 x)) (v (uniformTilt.coeff p B 0 y)) := by
  have hx : v (uniformTilt.coeff p B m x) ^ p ^ m = v (uniformTilt.coeff p B 0 x) := by
    rw [← map_pow, ← uniformTilt.coeff_pow_p_pow x 0 m, zero_add]
  have hy : v (uniformTilt.coeff p B m y) ^ p ^ m = v (uniformTilt.coeff p B 0 y) := by
    rw [← map_pow, ← uniformTilt.coeff_pow_p_pow y 0 m, zero_add]
  rw [map_pow]
  calc v (uniformTilt.coeff p B m x + uniformTilt.coeff p B m y) ^ p ^ m
      ≤ max (v (uniformTilt.coeff p B m x)) (v (uniformTilt.coeff p B m y)) ^ p ^ m :=
        pow_le_pow_left' (v.map_add _ _) (p ^ m)
    _ = max (v (uniformTilt.coeff p B m x) ^ p ^ m) (v (uniformTilt.coeff p B m y) ^ p ^ m) := by
        rcases le_total (v (uniformTilt.coeff p B m x)) (v (uniformTilt.coeff p B m y)) with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h _)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h _)]
    _ = max (v (uniformTilt.coeff p B 0 x)) (v (uniformTilt.coeff p B 0 y)) := by rw [hx, hy]

/-- **Scholze's sharp pullback valuation**: given a continuous valuation `v : Valuation B Γ₀` on a
complete Hausdorff uniform Tate ring `B` in which `p` is topologically nilpotent, `x ↦ v(x♯)`
(`x♯ = uniformTilt.coeff p B 0 x`) defines a valuation on `uniformTilt p B`. -/
@[expose] noncomputable def tiltValuation {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation B Γ₀} (hv : v.IsContinuous) :
    Valuation (uniformTilt p B) Γ₀ where
  toFun x := v (uniformTilt.coeff p B 0 x)
  map_zero' := by rw [uniformTilt.coeff_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add_le_max' x y := by
    by_cases hz : v (uniformTilt.coeff p B 0 (x + y)) = 0
    · rw [hz]; simp
    · have hev : ∀ᶠ m in Filter.atTop,
          v ((uniformTilt.coeff p B (0 + m) x + uniformTilt.coeff p B (0 + m) y) ^ p ^ m) =
            v (uniformTilt.coeff p B 0 (x + y)) :=
        (uniformTilt.coeff_add x y 0).eventually (hv.eventually_eq hz)
      obtain ⟨m, hm⟩ := hev.exists
      rw [zero_add] at hm
      rw [← hm]
      exact vpow_coeff_le_max p v x y m

/-- Evaluation of `tiltValuation p hv` at `x : uniformTilt p B` equals `v (coeff p B 0 x)`. -/
@[simp, grind =]
theorem tiltValuation_apply {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation B Γ₀} (hv : v.IsContinuous) (x : uniformTilt p B) :
    tiltValuation p hv x = v (uniformTilt.coeff p B 0 x) :=
  rfl

/-- `tiltValuation p hv` is a continuous valuation on `uniformTilt p B`. -/
theorem isContinuous_tiltValuation {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation B Γ₀} (hv : v.IsContinuous) :
    (tiltValuation p hv).IsContinuous := by
  rw [Valuation.isContinuous_def] at hv ⊢
  intro y
  change IsOpen (uniformTilt.coeff p B 0 ⁻¹' {b : B | v b < v (uniformTilt.coeff p B 0 y)})
  exact (hv (uniformTilt.coeff p B 0 y)).preimage (uniformTilt.continuous_coeff 0)

/-- Equivalent continuous valuations on `B` induce equivalent tilted valuations on
`uniformTilt p B`. -/
theorem isEquiv_tiltValuation {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [LinearOrderedCommGroupWithZero Γ₁] {v : Valuation B Γ₀} {w : Valuation B Γ₁}
    (hv : v.IsContinuous) (hw : w.IsContinuous) (heq : v.IsEquiv w) :
    (tiltValuation p hv).IsEquiv (tiltValuation p hw) :=
  fun x y ↦ heq (uniformTilt.coeff p B 0 x) (uniformTilt.coeff p B 0 y)

variable (B) in
/-- Continuous valuation spectrum tilting map `Cont(B) → Cont(B♭)` sending a continuous point
`x : ↥(cont B)` to the class of `tiltValuation p`. -/
@[expose] noncomputable def contTilt (x : ↥(cont B)) : ↥(cont (uniformTilt p B)) :=
  let hx : x.1.valuation.IsContinuous := (isContinuous_def x.1).mp ((mem_cont_iff x.1).mp x.2)
  ⟨ofValuation (tiltValuation p hx),
    (mem_cont_iff _).mpr <|
      (isContinuous_ofValuation_iff _).mpr (isContinuous_tiltValuation p hx)⟩

/-- Exact valuative-relation comparison for `contTilt p B`:
`(contTilt p B x)(f) ≤ (contTilt p B x)(s)` holds if and only if `x(f♯) ≤ x(s♯)`. -/
theorem contTilt_vle_iff (x : ↥(cont B)) (f s : uniformTilt p B) :
    (contTilt p B x).1.toValuativeRel.vle f s ↔
      x.1.toValuativeRel.vle (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 s) := by
  change (ofValuation (tiltValuation p _)).toValuativeRel.vle f s ↔ _
  rw [vle_ofValuation, tiltValuation_apply, tiltValuation_apply, valuation_le_iff]

/-- Preimage of a basic open `Spv(B♭)(f/s)` under `contTilt p B` is `Spv(B)(f♯/s♯) ∩ Cont(B)`. -/
theorem preimage_contTilt_basicOpen (f s : uniformTilt p B) :
    (fun x : ↥(cont B) ↦ (contTilt p B x).1) ⁻¹' basicOpen f s =
      Subtype.val ⁻¹' basicOpen (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 s) := by
  ext x
  simp [mem_basicOpen_iff, contTilt_vle_iff]

variable (B) in
/-- `contTilt p B : ↥(cont B) → ↥(cont (uniformTilt p B))` is continuous. -/
theorem continuous_contTilt : Continuous (contTilt p B) := by
  refine Continuous.subtype_mk ?_ _
  rw [instTopologicalSpace_eq_generateFrom, continuous_generateFrom_iff]
  rintro _ ⟨f, s, rfl⟩
  convert (isOpen_basicOpen (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 s)).preimage
    continuous_subtype_val using 1
  exact preimage_contTilt_basicOpen p f s

/-- `contTilt p B` preserves specialization `x ⤳ y` on continuous valuation spectra. -/
theorem contTilt_specializes {x y : ↥(cont B)} (h : x ⤳ y) :
    contTilt p B x ⤳ contTilt p B y :=
  h.map (continuous_contTilt p B)

end TiltValuation

/-! ### 2. Adic Spectrum Tilting Map, Rational-Subset Law, Naturality, and Char-`p` Homeomorphism -/

section SpaTilt

variable (p : ℕ) [hp : Fact p.Prime]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]

/-- **Adic spectrum tilting map** `Spa(B, B⁺) → Spa(B♭, B♭⁺)` associated to a Huber pair
`P : Pair B` whose uniform Tate ring `B` has a Tate tilt. -/
@[expose] noncomputable def spaTilt (P : Pair B) (x : ↥(spa P.plus)) :
    ↥(spa (P.tilt (p := p)).plus) :=
  let hxc : x.1 ∈ cont B := (mem_cont_iff x.1).mpr ((mem_spa_iff P.plus x.1).mp x.2).1
  ⟨(contTilt p B ⟨x.1, hxc⟩).1, by
    rw [mem_spa_iff]
    refine ⟨(mem_cont_iff _).mp (contTilt p B ⟨x.1, hxc⟩).2, fun a ha ↦ ?_⟩
    rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero] at ha
    have h1 : uniformTilt.coeff p B 0 1 = 1 := map_one _
    rw [contTilt_vle_iff, h1]
    exact ((mem_spa_iff P.plus x.1).mp x.2).2 _ ha⟩

/-- Underlying valuative-relation comparison for `spaTilt p P`. -/
theorem spaTilt_vle_iff (P : Pair B) (x : ↥(spa P.plus)) (f s : uniformTilt p B) :
    (spaTilt p P x).1.toValuativeRel.vle f s ↔
      x.1.toValuativeRel.vle (uniformTilt.coeff p B 0 f) (uniformTilt.coeff p B 0 s) :=
  contTilt_vle_iff p
    ⟨x.1, (mem_cont_iff x.1).mpr ((mem_spa_iff P.plus x.1).mp x.2).1⟩ f s

/-- `spaTilt p P : ↥(spa P.plus) → ↥(spa (P.tilt (p := p)).plus)` is continuous. -/
theorem continuous_spaTilt (P : Pair B) : Continuous (spaTilt p P) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.comp <|
    (continuous_contTilt p B).comp
      (Continuous.subtype_mk continuous_subtype_val fun x ↦
        (mem_cont_iff x.1).mpr ((mem_spa_iff P.plus x.1).mp x.2).1)

/-- `spaTilt p P` preserves specialization `x ⤳ y` in `Spa(B, B⁺)`. -/
theorem spaTilt_specializes (P : Pair B) {x y : ↥(spa P.plus)} (h : x ⤳ y) :
    spaTilt p P x ⤳ spaTilt p P y :=
  h.map (continuous_spaTilt p P)

/-- **Scholze's Rational-Subset Preimage Identity**: for every finite set `T ⊆ B♭` and denominator
`s ∈ B♭`, the preimage under `spaTilt p P` of the rational subset `R(T/s) ⊆ Spa(B♭, B♭⁺)` equals
the rational subset `R(T♯ / s♯) ⊆ Spa(B, B⁺)`. -/
theorem preimage_spaTilt_spaBasicOpen [DecidableEq B] (P : Pair B)
    (T : Finset (uniformTilt p B)) (s : uniformTilt p B) :
    spaTilt p P ⁻¹' (spaBasicOpen (P.tilt (p := p)).plus T s : Set ↥(spa (P.tilt (p := p)).plus)) =
      (spaBasicOpen P.plus (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 s) :
        Set ↥(spa P.plus)) := by
  ext x
  rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_spaBasicOpen, mem_spaBasicOpen,
    mem_rationalSubset_iff, mem_rationalSubset_iff]
  have hs0 : uniformTilt.coeff p B 0 0 = 0 := uniformTilt.coeff_zero 0
  refine ⟨fun ⟨_, hT, hs⟩ ↦ ⟨x.2, ?_, ?_⟩, fun ⟨_, hT, hs⟩ ↦ ⟨(spaTilt p P x).2, ?_, ?_⟩⟩
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (spaTilt_vle_iff p P x t s).mp (hT t ht)
  · intro h0
    exact hs ((spaTilt_vle_iff p P x s 0).mpr (hs0.symm ▸ h0))
  · intro t ht
    exact (spaTilt_vle_iff p P x t s).mpr
      (hT (uniformTilt.coeff p B 0 t) (Finset.mem_image_of_mem _ ht))
  · intro h0
    exact hs (hs0 ▸ (spaTilt_vle_iff p P x s 0).mp h0)

/-- **Functoriality of `spaTilt` along Huber-pair morphisms**: for any morphism `f : Pair.Hom P Q`,
tilting commutes with `Pair.Hom.spaComap`
(`spaTilt p P ∘ f.spaComap = (f.tilt).spaComap ∘ spaTilt p Q`). -/
theorem spaTilt_spaComap {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
    [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)]
    {P : Pair B} {Q : Pair C} (f : Pair.Hom P Q) (y : ↥(spa Q.plus)) :
    spaTilt p P (f.spaComap y) = (f.tilt (p := p)).spaComap (spaTilt p Q y) := by
  apply Subtype.ext
  apply ValuationSpectrum.ext'
  intro a b
  rw [spaTilt_vle_iff, Pair.Hom.spaComap_def, spaComap_val, comap_vle,
    Pair.Hom.spaComap_def, spaComap_val, comap_vle, spaTilt_vle_iff,
    Pair.Hom.toRingHom_tilt, uniformTilt.coeff_map, uniformTilt.coeff_map]

/-- In characteristic `p` (`[CharP B p]` and `[PerfectRing B p]`), `spaTilt p P` is a homeomorphism
`↥(spa P.plus) ≃ₜ ↥(spa (P.tilt (p := p)).plus)`, with inverse induced by the canonical topological
ring equivalence `uniformTilt.equivOfCharP : uniformTilt p B ≃+* B`. -/
@[expose] noncomputable def spaTiltHomeomorphOfCharP [CharP B p] [PerfectRing B p] (P : Pair B) :
    ↥(spa P.plus) ≃ₜ ↥(spa (P.tilt (p := p)).plus) :=
  let φ : Pair.Hom (P.tilt (p := p)) P :=
    { toRingHom := (uniformTilt.equivOfCharP p B).toRingHom
      continuous_toRingHom := uniformTilt.continuous_equivOfCharP p B
      map_mem_plus := fun x hx ↦ by
        rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero] at hx
        simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          uniformTilt.equivOfCharP_apply] using hx }
  let ψ : Pair.Hom P (P.tilt (p := p)) :=
    { toRingHom := (uniformTilt.equivOfCharP p B).symm.toRingHom
      continuous_toRingHom := uniformTilt.continuous_equivOfCharP_symm p B
      map_mem_plus := fun b hb ↦ by
        rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero]
        have h0 : uniformTilt.coeff p B 0 ((uniformTilt.equivOfCharP p B).symm b) = b := by
          rw [← uniformTilt.equivOfCharP_apply, RingEquiv.apply_symm_apply]
        simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h0.symm ▸ hb }
  have hspa_eq : spaTilt p P = φ.spaComap := by
    ext x : 1
    apply Subtype.ext
    apply ValuationSpectrum.ext'
    intro a b
    rw [spaTilt_vle_iff, Pair.Hom.spaComap_def, spaComap_val, comap_vle]
    change _ ↔ x.1.toValuativeRel.vle (uniformTilt.equivOfCharP p B a)
      (uniformTilt.equivOfCharP p B b)
    rw [uniformTilt.equivOfCharP_apply, uniformTilt.equivOfCharP_apply]
  { toFun := spaTilt p P
    invFun := ψ.spaComap
    left_inv := fun x ↦ by
      rw [hspa_eq]
      apply Subtype.ext
      apply ValuationSpectrum.ext'
      intro a b
      rw [Pair.Hom.spaComap_def, Pair.Hom.spaComap_def, spaComap_val, spaComap_val,
        comap_vle, comap_vle]
      change x.1.toValuativeRel.vle
        (uniformTilt.equivOfCharP p B ((uniformTilt.equivOfCharP p B).symm a))
        (uniformTilt.equivOfCharP p B ((uniformTilt.equivOfCharP p B).symm b)) ↔ _
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    right_inv := fun y ↦ by
      rw [hspa_eq]
      apply Subtype.ext
      apply ValuationSpectrum.ext'
      intro a b
      rw [Pair.Hom.spaComap_def, Pair.Hom.spaComap_def, spaComap_val, spaComap_val,
        comap_vle, comap_vle]
      change y.1.toValuativeRel.vle
        ((uniformTilt.equivOfCharP p B).symm (uniformTilt.equivOfCharP p B a))
        ((uniformTilt.equivOfCharP p B).symm (uniformTilt.equivOfCharP p B b)) ↔ _
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    continuous_toFun := continuous_spaTilt p P
    continuous_invFun := ψ.continuous_spaComap }

end SpaTilt

/-! ### 3. Perfectoid Permanence, Classical-to-Adic Bridge, and Fargues–Fontaine Descent -/

section PerfectoidAdicAndFarguesFontaine

/-- In every perfectoid Tate ring `R` at a prime `p`, `(p : R)` is topologically nilpotent. -/
theorem isTopologicallyNilpotent_natCast_of_perfectoid (p : ℕ) [hp : Fact p.Prime]
    (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] :
    IsTopologicallyNilpotent (p : R) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ϖ, hϖ, ⟨c, hc⟩, -, -⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := R)
  have hcR : (p : R) = (ϖ : R) ^ p * (c : R) := by
    simpa only [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow] using
      congrArg (Subtype.val : powerBoundedSubring R → R) hc
  rw [hcR, mul_comm]
  exact (mem_powerBoundedSubring.mp c.2).isTopologicallyNilpotent_mul
    (hϖ.isTopologicallyNilpotent.pow (NeZero.ne p))

/-- Every perfectoid Tate ring `R` at a prime `p` has a Tate analytic tilt `uniformTilt p R`. -/
theorem isTateRing_uniformTilt_of_perfectoid (p : ℕ) [hp : Fact p.Prime]
    (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] :
    let _ : IsUniform R := IsPerfectoidTateRing.isUniform (p := p)
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    let _ : Fact (IsTopologicallyNilpotent (p : R)) :=
      ⟨isTopologicallyNilpotent_natCast_of_perfectoid p R⟩
    IsTateRing (uniformTilt p R) := by
  let _ : IsUniform R := IsPerfectoidTateRing.isUniform (p := p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fact (IsTopologicallyNilpotent (p : R)) :=
    ⟨isTopologicallyNilpotent_natCast_of_perfectoid p R⟩
  exact RingHom.isTateRing_uniformTilt (p := p) (RingHom.id R) continuous_id

/-- Every perfectoid Tate ring `R` at a prime `p` tilts to a perfectoid Tate ring
`uniformTilt p R` of characteristic `p`. -/
theorem isPerfectoidTateRing_uniformTilt_of_perfectoid (p : ℕ) [hp : Fact p.Prime]
    (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] :
    let _ : IsUniform R := IsPerfectoidTateRing.isUniform (p := p)
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    let _ : Fact (IsTopologicallyNilpotent (p : R)) :=
      ⟨isTopologicallyNilpotent_natCast_of_perfectoid p R⟩
    let _ : IsTateRing (uniformTilt p R) := isTateRing_uniformTilt_of_perfectoid p R
    IsPerfectoidTateRing p (uniformTilt p R) := by
  let _ : IsUniform R := IsPerfectoidTateRing.isUniform (p := p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fact (IsTopologicallyNilpotent (p : R)) :=
    ⟨isTopologicallyNilpotent_natCast_of_perfectoid p R⟩
  exact RingHom.isPerfectoidTateRing_uniformTilt (p := p) (RingHom.id R) continuous_id

/-- Bundled affinoid adic space `Spa(A, A⁺) : TauCeti.AdicSpace.{u}` attached to a sheafy Huber
ring `A`, a pair of definition `P`, and a ring of integral elements `Aplus` containing
`P.ringOfDefinition`. -/
@[expose]
noncomputable def affinoidAdicSpace {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] (P : PairOfDefinition A) {Aplus : Subring A}
    (hAplus : IsRingOfIntegralElements Aplus) (hP : P.ringOfDefinition ≤ Aplus)
    (hA : IsSheafyRing A) :
    TauCeti.AdicSpace.{u} :=
  ⟨presentationLimitPreAdicSpace P Aplus hAplus.isPowerBounded_of_mem hP,
    isAdic_presentationLimitPreAdicSpace_of_isSheafyRing P hAplus hP hA⟩

/-- Underlying pre-adic space of `affinoidAdicSpace`. -/
@[simp, grind =]
theorem affinoidAdicSpace_obj {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] (P : PairOfDefinition A) {Aplus : Subring A}
    (hAplus : IsRingOfIntegralElements Aplus) (hP : P.ringOfDefinition ≤ Aplus)
    (hA : IsSheafyRing A) :
    (affinoidAdicSpace P hAplus hP hA).obj =
      presentationLimitPreAdicSpace P Aplus hAplus.isPowerBounded_of_mem hP :=
  rfl

/-- Huber's classical-to-adic point embedding `MaximalSpectrum A → spa (powerBoundedSubring A)` for
any nonarchimedean topological `K`-algebra `A` topologically of finite type over a complete
nonarchimedean field `K`. -/
@[expose]
noncomputable def classicalPointsToSpa (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [Algebra K A] [ContinuousSMul K A]
    (hA : IsTopologicallyFiniteType (algebraMap K A)) :
    MaximalSpectrum A → spa (powerBoundedSubring A) :=
  maximalSpectrumToSpa K hA

/-- `classicalPointsToSpa K hA` is injective. -/
theorem classicalPointsToSpa_injective (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [Algebra K A] [ContinuousSMul K A]
    (hA : IsTopologicallyFiniteType (algebraMap K A)) :
    Function.Injective (classicalPointsToSpa K hA) :=
  maximalSpectrumToSpa_injective

/-- The image of `classicalPointsToSpa K hA` in `Spa(A, A°)` consists precisely of the points with
maximal support ideal. -/
theorem range_classicalPointsToSpa (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [Algebra K A] [ContinuousSMul K A]
    (hA : IsTopologicallyFiniteType (algebraMap K A)) :
    Set.range (classicalPointsToSpa K hA) = {x | x.1.supp.IsMaximal} :=
  range_maximalSpectrumToSpa

section FarguesFontaineBridge

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p]
  [TopologicalSpace (WittVector p R)] [IsTopologicalRing (WittVector p R)] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), WittVector.teichmuller p ϖ}))
  (h : (TauCeti.FarguesFontaine.spaYPresheaf P ϖ).IsSheaf)

/-- Universal descent morphism `𝒳 = spaXAdicSpace P hI h ⟶ Z` in `TauCeti.AdicSpace` induced by a
Frobenius-invariant morphism `g : spaYAdicSpace P hI h ⟶ Z`. -/
@[expose] noncomputable def farguesFontaineAdicDesc {Z : TauCeti.AdicSpace.{u}}
    (g : TauCeti.FarguesFontaine.spaYAdicSpace P hI h ⟶ Z)
    (hg : TauCeti.FarguesFontaine.spaYAdicFrobenius P hI h ≫ g = g) :
    TauCeti.FarguesFontaine.spaXAdicSpace P hI h ⟶ Z :=
  (TauCeti.FarguesFontaine.isColimitQuotientAdicCofork P hI h).desc
    (Cofork.ofπ g ((Category.id_comp g).trans hg.symm))

/-- Composing the Fargues–Fontaine quotient projection `quotientAdicHom` with
`farguesFontaineAdicDesc` recovers `g`. -/
@[reassoc (attr := simp), grind =]
theorem quotientAdicHom_farguesFontaineAdicDesc {Z : TauCeti.AdicSpace.{u}}
    (g : TauCeti.FarguesFontaine.spaYAdicSpace P hI h ⟶ Z)
    (hg : TauCeti.FarguesFontaine.spaYAdicFrobenius P hI h ≫ g = g) :
    TauCeti.FarguesFontaine.quotientAdicHom P hI h ≫ farguesFontaineAdicDesc P hI h g hg = g :=
  (TauCeti.FarguesFontaine.isColimitQuotientAdicCofork P hI h).fac
    (Cofork.ofπ g ((Category.id_comp g).trans hg.symm)) WalkingParallelPair.one

/-- **Universal Frobenius-quotient bijection for the adic Fargues–Fontaine curve**: morphisms out of
`𝒳 = spaXAdicSpace P hI h` into any adic space `Z` correspond bijectively to Frobenius-invariant
morphisms out of `𝒴 = spaYAdicSpace P hI h`. -/
@[expose] noncomputable def farguesFontaineAdicHomEquiv (Z : TauCeti.AdicSpace.{u}) :
    (TauCeti.FarguesFontaine.spaXAdicSpace P hI h ⟶ Z) ≃
      {g : TauCeti.FarguesFontaine.spaYAdicSpace P hI h ⟶ Z //
        TauCeti.FarguesFontaine.spaYAdicFrobenius P hI h ≫ g = g} where
  toFun m := ⟨TauCeti.FarguesFontaine.quotientAdicHom P hI h ≫ m, by
    rw [← Category.assoc, TauCeti.FarguesFontaine.spaYAdicFrobenius_comp_quotientAdicHom]⟩
  invFun g := farguesFontaineAdicDesc P hI h g.1 g.2
  left_inv m := by
    symm
    refine (TauCeti.FarguesFontaine.isColimitQuotientAdicCofork P hI h).uniq
      (Cofork.ofπ (TauCeti.FarguesFontaine.quotientAdicHom P hI h ≫ m)
        ((Category.id_comp _).trans <| by
          rw [← Category.assoc, TauCeti.FarguesFontaine.spaYAdicFrobenius_comp_quotientAdicHom]))
      m fun j ↦ ?_
    cases j
    · simp
    · rfl
  right_inv g := Subtype.ext <|
    (TauCeti.FarguesFontaine.isColimitQuotientAdicCofork P hI h).fac
      (Cofork.ofπ g.1 ((Category.id_comp g.1).trans g.2.symm)) WalkingParallelPair.one

end FarguesFontaineBridge

/-- Concrete `p`-adic separation theorem: for every prime `p`, `ℂ_[p]` is a perfectoid Tate field
whose analytic tilt `uniformTilt p ℂ_[p]` is a perfectoid Tate ring of characteristic `p` admitting
the continuous adic tilting map `spaTilt` on its power-bounded Huber pair, whereas `ℚ_[p]` is not a
perfectoid Tate ring. -/
theorem padicComplex_perfectoid_tilt_and_padic_separation (p : ℕ) [hp : Fact p.Prime] :
    IsPerfectoidField p ℂ_[p] ∧
    ¬ IsPerfectoidTateRing p ℚ_[p] ∧
    (let _ : IsUniform ℂ_[p] := IsPerfectoidTateRing.isUniform (p := p)
     let _ : NeZero p := ⟨hp.out.ne_zero⟩
     let _ : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
       ⟨isTopologicallyNilpotent_natCast_of_perfectoid p ℂ_[p]⟩
     let _ : IsTateRing (uniformTilt p ℂ_[p]) := isTateRing_uniformTilt_of_perfectoid p ℂ_[p]
     IsPerfectoidTateRing p (uniformTilt p ℂ_[p]) ∧
       CharP (uniformTilt p ℂ_[p]) p ∧
       Continuous (spaTilt p (Pair.powerBounded ℂ_[p]))) := by
  let _ : IsUniform ℂ_[p] := IsPerfectoidTateRing.isUniform (p := p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
    ⟨isTopologicallyNilpotent_natCast_of_perfectoid p ℂ_[p]⟩
  let _ : IsTateRing (uniformTilt p ℂ_[p]) := isTateRing_uniformTilt_of_perfectoid p ℂ_[p]
  exact ⟨inferInstance, not_isPerfectoidTateRing_padic p,
    isPerfectoidTateRing_uniformTilt_of_perfectoid p ℂ_[p], inferInstance,
    continuous_spaTilt p (Pair.powerBounded ℂ_[p])⟩

end PerfectoidAdicAndFarguesFontaine

end PaperLib.AlgebraicGeometry.AdicSpace
