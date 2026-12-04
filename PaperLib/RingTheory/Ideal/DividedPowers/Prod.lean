module

public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Ideal.Prod

/-!
# Binary and Indexed Products of Divided Power Ideals

Let `A` and `B` be commutative semirings equipped with divided power ideals `(I, hI)` and `(J, hJ)`,
and let `{A i}` (`i : ι`) be an arbitrary indexed family of commutative semirings equipped with
divided power ideals `(I i, hI i)`. This file constructs the canonical coordinatewise divided power
structures on the binary product ideal `I.prod J ⊆ A × B` and on the indexed product ideal
`Ideal.pi I ⊆ ∀ i, A i`, proves their universal mapping bijections for divided power morphisms,
classifies all divided power structures on `I.prod J` via the orthogonal idempotents `(1, 0)` and
`(0, 1)`, and establishes sub-divided-power stability and infinite-index strictness of the finitely
supported box-product ideal `PaperLib.Ideal.boxPi I ⊆ Ideal.pi I`.

## Main definitions

* `PaperLib.DividedPowers.prod`, `PaperLib.DividedPowers.DPMorphism.fst`,
  `PaperLib.DividedPowers.DPMorphism.snd`, `PaperLib.DividedPowers.DPMorphism.prod`,
  `PaperLib.DividedPowers.DPMorphism.prodEquiv`, `PaperLib.DividedPowers.DPMorphism.prodMap`:
  binary Cartesian product divided power structure on `I.prod J`, projections, universal pairing
  bijection, and Cartesian functoriality.
* `PaperLib.DividedPowers.fstOfProd`, `PaperLib.DividedPowers.sndOfProd`,
  `PaperLib.DividedPowers.prodEquiv`:
  extracted factor divided power structures and classification equivalence
  `DividedPowers (I.prod J) ≃ DividedPowers I × DividedPowers J`.
* `PaperLib.DividedPowers.pi`, `PaperLib.DividedPowers.DPMorphism.eval`,
  `PaperLib.DividedPowers.DPMorphism.pi`, `PaperLib.DividedPowers.DPMorphism.piEquiv`:
  arbitrary indexed product divided power structure on `Ideal.pi I` and universal mapping
  bijection.
* `PaperLib.Ideal.boxPi`, `PaperLib.DividedPowers.SubDPIdeal.boxPi`:
  finitely supported box-product ideal and its bundled sub-divided-power ideal.

## Main results

* `PaperLib.DividedPowers.prod_dpow_def`, `PaperLib.DividedPowers.prod_dpow_of_mem`,
  `PaperLib.DividedPowers.prod_dpow_of_notMem`, `PaperLib.DividedPowers.fst_prod_dpow_of_mem`,
  `PaperLib.DividedPowers.snd_prod_dpow_of_mem`, `PaperLib.DividedPowers.prod_dpow_inl_of_mem`,
  `PaperLib.DividedPowers.prod_dpow_inr_of_mem`:
  evaluation formulas for `PaperLib.DividedPowers.prod`.
* `PaperLib.DividedPowers.isDPMorphism_fst`, `PaperLib.DividedPowers.isDPMorphism_snd`,
  `PaperLib.DividedPowers.isDPMorphism_prod_iff`,
  `PaperLib.DividedPowers.isDPMorphism_prodMap_iff`:
  universal characterizations of divided power morphisms into and between binary products.
* `PaperLib.DividedPowers.dpow_eq_fstOfProd_sndOfProd_of_mem`,
  `PaperLib.DividedPowers.eq_fstOfProd_prod_sndOfProd`:
  classification of all divided power structures on `I.prod J` via orthogonal idempotents.
* `PaperLib.DividedPowers.pi_dpow_def`, `PaperLib.DividedPowers.pi_dpow_of_mem`,
  `PaperLib.DividedPowers.pi_dpow_apply_of_mem`, `PaperLib.DividedPowers.pi_dpow_of_notMem`,
  `PaperLib.DividedPowers.isDPMorphism_eval`, `PaperLib.DividedPowers.isDPMorphism_pi_iff`:
  evaluation and universal characterization for `PaperLib.DividedPowers.pi`.
* `PaperLib.Ideal.mem_boxPi`, `PaperLib.Ideal.mem_boxPi_const_iff`, `PaperLib.Ideal.boxPi_def`,
  `PaperLib.Ideal.boxPi_le_pi`, `PaperLib.Ideal.boxPi_eq_pi_of_finite`,
  `PaperLib.DividedPowers.isSubDPIdeal_boxPi`, `PaperLib.Ideal.boxPi_nat_rat_top_lt_pi`:
  sub-divided-power stability, finite-index coincidence with `Ideal.pi`, and infinite-index
  strictness over `ℚ`.
* `PaperLib.DividedPowers.exists_isDPMorphism_and_not_isDPMorphism_rat_prod`:
  positive and negative `[Nontrivial]` witnesses for divided power morphisms on `ℚ × ℚ`.

## References

* Pierre Berthelot and Arthur Ogus, *Notes on Crystalline Cohomology*,
  Princeton University Press (1978), §3.
* Norbert Roby, *Les Algèbres à Puissances Divisées*,
  Bulletin des Sciences Mathématiques (1965).
-/

public section

namespace PaperLib

open _root_.DividedPowers
open _root_.Ideal

namespace DividedPowers

/-! ### 1. Binary Cartesian Product of Divided Power Ideals -/

section BinaryProd

variable {A B C A₁ B₁ A₂ B₂ : Type*}
  [CommSemiring A] [CommSemiring B] [CommSemiring C]
  [CommSemiring A₁] [CommSemiring B₁] [CommSemiring A₂] [CommSemiring B₂]
  {I : Ideal A} {J : Ideal B} {K : Ideal C}
  {I₁ : Ideal A₁} {J₁ : Ideal B₁} {I₂ : Ideal A₂} {J₂ : Ideal B₂}

/-- Binary Cartesian product divided power structure `γ × δ` on `I.prod J ⊆ A × B`, sending
`x ∈ I.prod J` to `(hI.dpow n x.1, hJ.dpow n x.2)` and elements outside `I.prod J` to `0`. -/
noncomputable def prod (hI : DividedPowers I) (hJ : DividedPowers J) :
    DividedPowers (I.prod J) where
  dpow n x := @ite _ (x ∈ I.prod J) (Classical.propDecidable _) (hI.dpow n x.1, hJ.dpow n x.2) 0
  dpow_null {n x} hx := ite_eq_right hx
  dpow_zero {x} hx := by
    rw [ite_eq_left hx]
    exact Prod.ext (hI.dpow_zero hx.1) (hJ.dpow_zero hx.2)
  dpow_one {x} hx := by
    rw [ite_eq_left hx]
    exact Prod.ext (hI.dpow_one hx.1) (hJ.dpow_one hx.2)
  dpow_mem {n x} hn hx := by
    rw [ite_eq_left hx]
    exact ⟨hI.dpow_mem hn hx.1, hJ.dpow_mem hn hx.2⟩
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ I.prod J := (I.prod J).add_mem hx hy
    have hx1 : x.1 ∈ I := hx.1
    have hx2 : x.2 ∈ J := hx.2
    have hy1 : y.1 ∈ I := hy.1
    have hy2 : y.2 ∈ J := hy.2
    rw [ite_eq_left hxy]
    refine Prod.ext ?_ ?_
    · change hI.dpow n (x.1 + y.1) = _
      rw [hI.dpow_add hx1 hy1, Prod.fst_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Prod.fst_mul, ite_eq_left hx, ite_eq_left hy]
    · change hJ.dpow n (x.2 + y.2) = _
      rw [hJ.dpow_add hx2 hy2, Prod.snd_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Prod.snd_mul, ite_eq_left hx, ite_eq_left hy]
  dpow_mul {n a x} hx := by
    have hax : a * x ∈ I.prod J := (I.prod J).mul_mem_left a hx
    rw [ite_eq_left hax, ite_eq_left hx]
    exact Prod.ext (hI.dpow_mul hx.1) (hJ.dpow_mul hx.2)
  mul_dpow {m n x} hx := by
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    exact Prod.ext (hI.mul_dpow hx.1) (hJ.mul_dpow hx.2)
  dpow_comp {m n x} hn hx := by
    have hnx : (hI.dpow n x.1, hJ.dpow n x.2) ∈ I.prod J :=
      ⟨hI.dpow_mem hn hx.1, hJ.dpow_mem hn hx.2⟩
    rw [ite_eq_left hx, ite_eq_left hnx, ite_eq_left hx]
    exact Prod.ext (hI.dpow_comp hn hx.1) (hJ.dpow_comp hn hx.2)

/-- Explicit piecewise formula for `(prod hI hJ).dpow`. -/
theorem prod_dpow_def (hI : DividedPowers I) (hJ : DividedPowers J) (n : ℕ) (x : A × B) :
    (prod hI hJ).dpow n x =
      @ite _ (x ∈ I.prod J) (Classical.propDecidable _) (hI.dpow n x.1, hJ.dpow n x.2) 0 := by
  rfl

@[simp, grind =]
theorem prod_dpow_of_mem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {x : A × B}
    (hx : x ∈ I.prod J) :
    (prod hI hJ).dpow n x = (hI.dpow n x.1, hJ.dpow n x.2) := by
  rw [prod_dpow_def, ite_eq_left hx]

@[simp, grind =]
theorem prod_dpow_of_notMem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {x : A × B}
    (hx : x ∉ I.prod J) :
    (prod hI hJ).dpow n x = 0 :=
  (prod hI hJ).dpow_null hx

/-- First coordinate of `(prod hI hJ).dpow n x` for `x ∈ I.prod J`. -/
theorem fst_prod_dpow_of_mem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {x : A × B}
    (hx : x ∈ I.prod J) :
    ((prod hI hJ).dpow n x).1 = hI.dpow n x.1 := by
  rw [prod_dpow_of_mem hI hJ hx]

/-- Second coordinate of `(prod hI hJ).dpow n x` for `x ∈ I.prod J`. -/
theorem snd_prod_dpow_of_mem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {x : A × B}
    (hx : x ∈ I.prod J) :
    ((prod hI hJ).dpow n x).2 = hJ.dpow n x.2 := by
  rw [prod_dpow_of_mem hI hJ hx]

/-- Evaluation of `(prod hI hJ).dpow n` on `(a, 0)` for `a ∈ I`. -/
theorem prod_dpow_inl_of_mem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {a : A}
    (ha : a ∈ I) :
    (prod hI hJ).dpow n (a, 0) = (hI.dpow n a, if n = 0 then 1 else 0) := by
  have ha0 : (a, (0 : B)) ∈ I.prod J := ⟨ha, J.zero_mem⟩
  rw [prod_dpow_of_mem hI hJ ha0]
  by_cases hn : n = 0
  · subst hn
    simp [hJ.dpow_zero J.zero_mem]
  · simp [hn, hJ.dpow_eval_zero hn]

/-- Evaluation of `(prod hI hJ).dpow n` on `(0, b)` for `b ∈ J`. -/
theorem prod_dpow_inr_of_mem (hI : DividedPowers I) (hJ : DividedPowers J) {n : ℕ} {b : B}
    (hb : b ∈ J) :
    (prod hI hJ).dpow n (0, b) = (if n = 0 then 1 else 0, hJ.dpow n b) := by
  have h0b : ((0 : A), b) ∈ I.prod J := ⟨I.zero_mem, hb⟩
  rw [prod_dpow_of_mem hI hJ h0b]
  by_cases hn : n = 0
  · subst hn
    simp [hI.dpow_zero I.zero_mem]
  · simp [hn, hI.dpow_eval_zero hn]

/-- The first projection `RingHom.fst A B : A × B →+* A` is a divided power morphism out of
`prod hI hJ`. -/
theorem isDPMorphism_fst (hI : DividedPowers I) (hJ : DividedPowers J) :
    IsDPMorphism (prod hI hJ) hI (RingHom.fst A B) where
  ideal_comp := (_root_.Ideal.map_fst_prod I J).le
  dpow_comp {n} x hx := by
    rw [prod_dpow_of_mem hI hJ hx]
    rfl

/-- The second projection `RingHom.snd A B : A × B →+* B` is a divided power morphism out of
`prod hI hJ`. -/
theorem isDPMorphism_snd (hI : DividedPowers I) (hJ : DividedPowers J) :
    IsDPMorphism (prod hI hJ) hJ (RingHom.snd A B) where
  ideal_comp := (_root_.Ideal.map_snd_prod I J).le
  dpow_comp {n} x hx := by
    rw [prod_dpow_of_mem hI hJ hx]
    rfl

/-- Bundled first projection `DPMorphism (DividedPowers.prod hI hJ) hI`. -/
noncomputable def DPMorphism.fst (hI : DividedPowers I) (hJ : DividedPowers J) :
    DPMorphism (DividedPowers.prod hI hJ) hI :=
  DPMorphism.mk' (isDPMorphism_fst hI hJ)

/-- Bundled second projection `DPMorphism (DividedPowers.prod hI hJ) hJ`. -/
noncomputable def DPMorphism.snd (hI : DividedPowers I) (hJ : DividedPowers J) :
    DPMorphism (DividedPowers.prod hI hJ) hJ :=
  DPMorphism.mk' (isDPMorphism_snd hI hJ)

@[simp, grind =]
theorem DPMorphism.fst_apply (hI : DividedPowers I) (hJ : DividedPowers J) (x : A × B) :
    DPMorphism.fst hI hJ x = x.1 := by
  rfl

@[simp]
theorem DPMorphism.fst_toRingHom (hI : DividedPowers I) (hJ : DividedPowers J) :
    (DPMorphism.fst hI hJ).toRingHom = RingHom.fst A B := by
  rfl

@[simp, grind =]
theorem DPMorphism.snd_apply (hI : DividedPowers I) (hJ : DividedPowers J) (x : A × B) :
    DPMorphism.snd hI hJ x = x.2 := by
  rfl

@[simp]
theorem DPMorphism.snd_toRingHom (hI : DividedPowers I) (hJ : DividedPowers J) :
    (DPMorphism.snd hI hJ).toRingHom = RingHom.snd A B := by
  rfl

/-- Universal property of binary product divided power ideals: `f.prod g : C →+* A × B` is a
divided power morphism into `prod hI hJ` if and only if both `f` and `g` are divided power
morphisms. -/
@[simp, grind =]
theorem isDPMorphism_prod_iff (hK : DividedPowers K) (hI : DividedPowers I) (hJ : DividedPowers J)
    (f : C →+* A) (g : C →+* B) :
    IsDPMorphism hK (prod hI hJ) (f.prod g) ↔
      IsDPMorphism hK hI f ∧ IsDPMorphism hK hJ g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  · simpa using (isDPMorphism_fst hI hJ).comp hI h
  · simpa using (isDPMorphism_snd hI hJ).comp hJ h
  · refine ⟨?_, fun {n} c hc ↦ ?_⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      exact ⟨hf.ideal_comp (Ideal.mem_map_of_mem f hc),
        hg.ideal_comp (Ideal.mem_map_of_mem g hc)⟩
    · have hmem : (f.prod g) c ∈ I.prod J :=
        ⟨hf.ideal_comp (Ideal.mem_map_of_mem f hc), hg.ideal_comp (Ideal.mem_map_of_mem g hc)⟩
      rw [prod_dpow_of_mem hI hJ hmem]
      exact Prod.ext (hf.dpow_comp c hc) (hg.dpow_comp c hc)

/-- Universal pairing `(f, g) : DPMorphism hK (DividedPowers.prod hI hJ)` of two bundled divided
power morphisms. -/
noncomputable def DPMorphism.prod {hK : DividedPowers K} {hI : DividedPowers I}
    {hJ : DividedPowers J} (f : DPMorphism hK hI) (g : DPMorphism hK hJ) :
    DPMorphism hK (DividedPowers.prod hI hJ) :=
  DPMorphism.mk' ((isDPMorphism_prod_iff hK hI hJ f.toRingHom g.toRingHom).mpr
    ⟨f.isDPMorphism, g.isDPMorphism⟩)

@[simp, grind =]
theorem DPMorphism.prod_apply {hK : DividedPowers K} {hI : DividedPowers I} {hJ : DividedPowers J}
    (f : DPMorphism hK hI) (g : DPMorphism hK hJ) (c : C) :
    DPMorphism.prod f g c = (f c, g c) := by
  rfl

@[simp]
theorem DPMorphism.prod_toRingHom {hK : DividedPowers K} {hI : DividedPowers I}
    {hJ : DividedPowers J} (f : DPMorphism hK hI) (g : DPMorphism hK hJ) :
    (DPMorphism.prod f g).toRingHom = f.toRingHom.prod g.toRingHom := by
  rfl

@[simp, grind =]
theorem DPMorphism.fst_comp_prod {hK : DividedPowers K} {hI : DividedPowers I}
    {hJ : DividedPowers J} (f : DPMorphism hK hI) (g : DPMorphism hK hJ) :
    (DPMorphism.fst hI hJ).comp (DPMorphism.prod f g) = f := by
  ext c
  rfl

@[simp, grind =]
theorem DPMorphism.snd_comp_prod {hK : DividedPowers K} {hI : DividedPowers I}
    {hJ : DividedPowers J} (f : DPMorphism hK hI) (g : DPMorphism hK hJ) :
    (DPMorphism.snd hI hJ).comp (DPMorphism.prod f g) = g := by
  ext c
  rfl

/-- Canonical bijection between bundled divided power morphisms into `DividedPowers.prod hI hJ` and
pairs of bundled divided power morphisms into `hI` and `hJ`. -/
noncomputable def DPMorphism.prodEquiv (hK : DividedPowers K) (hI : DividedPowers I)
    (hJ : DividedPowers J) :
    DPMorphism hK (DividedPowers.prod hI hJ) ≃ DPMorphism hK hI × DPMorphism hK hJ where
  toFun φ := ((DPMorphism.fst hI hJ).comp φ, (DPMorphism.snd hI hJ).comp φ)
  invFun fg := DPMorphism.prod fg.1 fg.2
  left_inv φ := by
    ext c <;> rfl
  right_inv fg := Prod.ext (DPMorphism.fst_comp_prod fg.1 fg.2) (DPMorphism.snd_comp_prod fg.1 fg.2)

@[simp]
theorem DPMorphism.prodEquiv_apply (hK : DividedPowers K) (hI : DividedPowers I)
    (hJ : DividedPowers J) (φ : DPMorphism hK (DividedPowers.prod hI hJ)) :
    DPMorphism.prodEquiv hK hI hJ φ =
      ((DPMorphism.fst hI hJ).comp φ, (DPMorphism.snd hI hJ).comp φ) := by
  rfl

@[simp]
theorem DPMorphism.prodEquiv_symm_apply (hK : DividedPowers K) (hI : DividedPowers I)
    (hJ : DividedPowers J) (fg : DPMorphism hK hI × DPMorphism hK hJ) :
    (DPMorphism.prodEquiv hK hI hJ).symm fg = DPMorphism.prod fg.1 fg.2 := by
  rfl

/-- Two-way characterization of Cartesian product maps `f.prodMap g : A₁ × B₁ →+* A₂ × B₂` as
divided power morphisms between binary product divided power ideals. -/
@[simp, grind =]
theorem isDPMorphism_prodMap_iff (hI₁ : DividedPowers I₁) (hJ₁ : DividedPowers J₁)
    (hI₂ : DividedPowers I₂) (hJ₂ : DividedPowers J₂) (f : A₁ →+* A₂) (g : B₁ →+* B₂) :
    IsDPMorphism (prod hI₁ hJ₁) (prod hI₂ hJ₂) (f.prodMap g) ↔
      IsDPMorphism hI₁ hI₂ f ∧ IsDPMorphism hJ₁ hJ₂ g := by
  have hfg : f.prodMap g = (f.comp (RingHom.fst A₁ B₁)).prod (g.comp (RingHom.snd A₁ B₁)) := by
    ext x <;> rfl
  rw [hfg, isDPMorphism_prod_iff]
  refine ⟨fun ⟨hf, hg⟩ ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦
    ⟨hf.comp hI₂ (isDPMorphism_fst hI₁ hJ₁), hg.comp hJ₂ (isDPMorphism_snd hI₁ hJ₁)⟩⟩
  · exact IsDPMorphism.of_comp (prod hI₁ hJ₁) hI₁ hI₂ (RingHom.fst A₁ B₁) f
      (_root_.Ideal.map_fst_prod I₁ J₁).symm (isDPMorphism_fst hI₁ hJ₁) hf
  · exact IsDPMorphism.of_comp (prod hI₁ hJ₁) hJ₁ hJ₂ (RingHom.snd A₁ B₁) g
      (_root_.Ideal.map_snd_prod I₁ J₁).symm (isDPMorphism_snd hI₁ hJ₁) hg

/-- Cartesian product `f × g` of two bundled divided power morphisms. -/
noncomputable def DPMorphism.prodMap {hI₁ : DividedPowers I₁} {hJ₁ : DividedPowers J₁}
    {hI₂ : DividedPowers I₂} {hJ₂ : DividedPowers J₂}
    (f : DPMorphism hI₁ hI₂) (g : DPMorphism hJ₁ hJ₂) :
    DPMorphism (DividedPowers.prod hI₁ hJ₁) (DividedPowers.prod hI₂ hJ₂) :=
  DPMorphism.mk' ((isDPMorphism_prodMap_iff hI₁ hJ₁ hI₂ hJ₂ f.toRingHom g.toRingHom).mpr
    ⟨f.isDPMorphism, g.isDPMorphism⟩)

@[simp, grind =]
theorem DPMorphism.prodMap_apply {hI₁ : DividedPowers I₁} {hJ₁ : DividedPowers J₁}
    {hI₂ : DividedPowers I₂} {hJ₂ : DividedPowers J₂}
    (f : DPMorphism hI₁ hI₂) (g : DPMorphism hJ₁ hJ₂) (x : A₁ × B₁) :
    DPMorphism.prodMap f g x = (f x.1, g x.2) := by
  rfl

@[simp]
theorem DPMorphism.prodMap_toRingHom {hI₁ : DividedPowers I₁} {hJ₁ : DividedPowers J₁}
    {hI₂ : DividedPowers I₂} {hJ₂ : DividedPowers J₂}
    (f : DPMorphism hI₁ hI₂) (g : DPMorphism hJ₁ hJ₂) :
    (DPMorphism.prodMap f g).toRingHom = f.toRingHom.prodMap g.toRingHom := by
  rfl

end BinaryProd

/-! ### 2. Classification of Divided Power Structures on Binary Product Ideals -/

section Classification

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A} {J : Ideal B}

private lemma snd_dpow_inl_eq_zero (hP : DividedPowers (I.prod J)) {n : ℕ} (hn : n ≠ 0) {a : A}
    (ha : a ∈ I) :
    (hP.dpow n (a, 0)).2 = 0 := by
  have ha0 : (a, (0 : B)) ∈ I.prod J := ⟨ha, J.zero_mem⟩
  have hmul : ((1 : A), (0 : B)) * (a, 0) = (a, 0) := by
    ext <;> simp
  have h := congrArg (RingHom.snd A B) (hP.dpow_mul (a := ((1 : A), (0 : B))) ha0 (n := n))
  rw [hmul, map_mul, map_pow] at h
  simpa [zero_pow hn] using h

private lemma fst_dpow_inr_eq_zero (hP : DividedPowers (I.prod J)) {n : ℕ} (hn : n ≠ 0) {b : B}
    (hb : b ∈ J) :
    (hP.dpow n (0, b)).1 = 0 := by
  have h0b : ((0 : A), b) ∈ I.prod J := ⟨I.zero_mem, hb⟩
  have hmul : ((0 : A), (1 : B)) * (0, b) = (0, b) := by
    ext <;> simp
  have h := congrArg (RingHom.fst A B) (hP.dpow_mul (a := ((0 : A), (1 : B))) h0b (n := n))
  rw [hmul, map_mul, map_pow] at h
  simpa [zero_pow hn] using h

private lemma dpow_inl_eq (hP : DividedPowers (I.prod J)) {n : ℕ} (hn : n ≠ 0) {a : A}
    (ha : a ∈ I) :
    hP.dpow n (a, 0) = ((hP.dpow n (a, 0)).1, 0) :=
  Prod.ext rfl (snd_dpow_inl_eq_zero hP hn ha)

/-- First factor divided power structure on `I` extracted from an arbitrary divided power structure
`hP` on `I.prod J` via `a ↦ (hP.dpow n (a, 0)).1` on `I`. -/
noncomputable def fstOfProd (hP : DividedPowers (I.prod J)) : DividedPowers I where
  dpow n a := @ite _ (a ∈ I) (Classical.propDecidable _) (hP.dpow n (a, 0)).1 0
  dpow_null hx := ite_eq_right hx
  dpow_zero {a} ha := by
    rw [ite_eq_left ha, hP.dpow_zero ⟨ha, J.zero_mem⟩]
    rfl
  dpow_one {a} ha := by
    rw [ite_eq_left ha, hP.dpow_one ⟨ha, J.zero_mem⟩]
  dpow_mem {n a} hn ha := by
    rw [ite_eq_left ha]
    exact (hP.dpow_mem hn ⟨ha, J.zero_mem⟩).1
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ I := I.add_mem hx hy
    have hx0 : (x, (0 : B)) ∈ I.prod J := ⟨hx, J.zero_mem⟩
    have hy0 : (y, (0 : B)) ∈ I.prod J := ⟨hy, J.zero_mem⟩
    rw [ite_eq_left hxy]
    have hadd : (x + y, (0 : B)) = (x, 0) + (y, 0) := by
      ext <;> simp
    rw [hadd, hP.dpow_add hx0 hy0, Prod.fst_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.fst_mul, ite_eq_left hx, ite_eq_left hy]
  dpow_mul {n r x} hx := by
    have hrx : r * x ∈ I := I.mul_mem_left r hx
    have hx0 : (x, (0 : B)) ∈ I.prod J := ⟨hx, J.zero_mem⟩
    rw [ite_eq_left hrx, ite_eq_left hx]
    have hmul : (r * x, (0 : B)) = (r, 0) * (x, 0) := by
      ext <;> simp
    have h := congrArg (RingHom.fst A B) (hP.dpow_mul (a := (r, (0 : B))) hx0 (n := n))
    rw [← hmul, map_mul, map_pow] at h
    exact h
  mul_dpow {m n x} hx := by
    have hx0 : (x, (0 : B)) ∈ I.prod J := ⟨hx, J.zero_mem⟩
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← Prod.fst_mul, hP.mul_dpow hx0,
      Prod.fst_mul, Prod.fst_natCast]
  dpow_comp {m n x} hn hx := by
    have hx0 : (x, (0 : B)) ∈ I.prod J := ⟨hx, J.zero_mem⟩
    have hnx : (hP.dpow n (x, 0)).1 ∈ I := (hP.dpow_mem hn hx0).1
    rw [ite_eq_left hx, ite_eq_left hnx, ite_eq_left hx, ← dpow_inl_eq hP hn hx,
      hP.dpow_comp hn hx0, Prod.fst_mul, Prod.fst_natCast]

/-- Explicit piecewise formula for `(fstOfProd hP).dpow`. -/
theorem fstOfProd_dpow_def (hP : DividedPowers (I.prod J)) (n : ℕ) (a : A) :
    (fstOfProd hP).dpow n a =
      @ite _ (a ∈ I) (Classical.propDecidable _) (hP.dpow n (a, 0)).1 0 := by
  rfl

@[simp, grind =]
theorem fstOfProd_dpow_of_mem (hP : DividedPowers (I.prod J)) {n : ℕ} {a : A} (ha : a ∈ I) :
    (fstOfProd hP).dpow n a = (hP.dpow n (a, 0)).1 := by
  rw [fstOfProd_dpow_def, ite_eq_left ha]

@[simp, grind =]
theorem fstOfProd_dpow_of_notMem (hP : DividedPowers (I.prod J)) {n : ℕ} {a : A} (ha : a ∉ I) :
    (fstOfProd hP).dpow n a = 0 :=
  (fstOfProd hP).dpow_null ha

private lemma dpow_inr_eq (hP : DividedPowers (I.prod J)) {n : ℕ} (hn : n ≠ 0) {b : B}
    (hb : b ∈ J) :
    hP.dpow n (0, b) = (0, (hP.dpow n (0, b)).2) :=
  Prod.ext (fst_dpow_inr_eq_zero hP hn hb) rfl

/-- Second factor divided power structure on `J` extracted from an arbitrary divided power structure
`hP` on `I.prod J` via `b ↦ (hP.dpow n (0, b)).2` on `J`. -/
noncomputable def sndOfProd (hP : DividedPowers (I.prod J)) : DividedPowers J where
  dpow n b := @ite _ (b ∈ J) (Classical.propDecidable _) (hP.dpow n (0, b)).2 0
  dpow_null hx := ite_eq_right hx
  dpow_zero {b} hb := by
    rw [ite_eq_left hb, hP.dpow_zero ⟨I.zero_mem, hb⟩]
    rfl
  dpow_one {b} hb := by
    rw [ite_eq_left hb, hP.dpow_one ⟨I.zero_mem, hb⟩]
  dpow_mem {n b} hn hb := by
    rw [ite_eq_left hb]
    exact (hP.dpow_mem hn ⟨I.zero_mem, hb⟩).2
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ J := J.add_mem hx hy
    have hx0 : ((0 : A), x) ∈ I.prod J := ⟨I.zero_mem, hx⟩
    have hy0 : ((0 : A), y) ∈ I.prod J := ⟨I.zero_mem, hy⟩
    rw [ite_eq_left hxy]
    have hadd : ((0 : A), x + y) = (0, x) + (0, y) := by
      ext <;> simp
    rw [hadd, hP.dpow_add hx0 hy0, Prod.snd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.snd_mul, ite_eq_left hx, ite_eq_left hy]
  dpow_mul {n r x} hx := by
    have hrx : r * x ∈ J := J.mul_mem_left r hx
    have hx0 : ((0 : A), x) ∈ I.prod J := ⟨I.zero_mem, hx⟩
    rw [ite_eq_left hrx, ite_eq_left hx]
    have hmul : ((0 : A), r * x) = (0, r) * (0, x) := by
      ext <;> simp
    have h := congrArg (RingHom.snd A B) (hP.dpow_mul (a := ((0 : A), r)) hx0 (n := n))
    rw [← hmul, map_mul, map_pow] at h
    exact h
  mul_dpow {m n x} hx := by
    have hx0 : ((0 : A), x) ∈ I.prod J := ⟨I.zero_mem, hx⟩
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← Prod.snd_mul, hP.mul_dpow hx0,
      Prod.snd_mul, Prod.snd_natCast]
  dpow_comp {m n x} hn hx := by
    have hx0 : ((0 : A), x) ∈ I.prod J := ⟨I.zero_mem, hx⟩
    have hnx : (hP.dpow n (0, x)).2 ∈ J := (hP.dpow_mem hn hx0).2
    rw [ite_eq_left hx, ite_eq_left hnx, ite_eq_left hx, ← dpow_inr_eq hP hn hx,
      hP.dpow_comp hn hx0, Prod.snd_mul, Prod.snd_natCast]

/-- Explicit piecewise formula for `(sndOfProd hP).dpow`. -/
theorem sndOfProd_dpow_def (hP : DividedPowers (I.prod J)) (n : ℕ) (b : B) :
    (sndOfProd hP).dpow n b =
      @ite _ (b ∈ J) (Classical.propDecidable _) (hP.dpow n (0, b)).2 0 := by
  rfl

@[simp, grind =]
theorem sndOfProd_dpow_of_mem (hP : DividedPowers (I.prod J)) {n : ℕ} {b : B} (hb : b ∈ J) :
    (sndOfProd hP).dpow n b = (hP.dpow n (0, b)).2 := by
  rw [sndOfProd_dpow_def, ite_eq_left hb]

@[simp, grind =]
theorem sndOfProd_dpow_of_notMem (hP : DividedPowers (I.prod J)) {n : ℕ} {b : B} (hb : b ∉ J) :
    (sndOfProd hP).dpow n b = 0 :=
  (sndOfProd hP).dpow_null hb

/-- Using the orthogonal idempotents `(1, 0)` and `(0, 1)` in `A × B`, any divided power structure
`hP` on `I.prod J` evaluates coordinatewise as `((fstOfProd hP).dpow n a, (sndOfProd hP).dpow n b)`
on every `(a, b) ∈ I.prod J`. -/
theorem dpow_eq_fstOfProd_sndOfProd_of_mem (hP : DividedPowers (I.prod J)) {n : ℕ} {a : A} {b : B}
    (hab : (a, b) ∈ I.prod J) :
    hP.dpow n (a, b) = ((fstOfProd hP).dpow n a, (sndOfProd hP).dpow n b) := by
  have ha : a ∈ I := hab.1
  have hb : b ∈ J := hab.2
  rw [fstOfProd_dpow_of_mem hP ha, sndOfProd_dpow_of_mem hP hb]
  by_cases hn : n = 0
  · subst hn
    rw [hP.dpow_zero hab, hP.dpow_zero ⟨ha, J.zero_mem⟩, hP.dpow_zero ⟨I.zero_mem, hb⟩]
  · have ha0 : (a, (0 : B)) ∈ I.prod J := ⟨ha, J.zero_mem⟩
    have h0b : ((0 : A), b) ∈ I.prod J := ⟨I.zero_mem, hb⟩
    have hsplit : (a, b) = (a, 0) + (0, b) := by
      ext <;> simp
    rw [hsplit, hP.dpow_add' ha0 h0b]
    have hkill : ∀ k ∈ Finset.range (n + 1), k ≠ 0 → k ≠ n →
        hP.dpow k (a, 0) * hP.dpow (n - k) (0, b) = 0 := by
      intro k hk hk0 hkn
      have hsub : n - k ≠ 0 := Nat.sub_ne_zero_of_lt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn)
      rw [dpow_inl_eq hP hk0 ha, dpow_inr_eq hP hsub hb]
      ext <;> simp
    rw [Finset.sum_range_succ, tsub_self, hP.dpow_zero h0b, mul_one]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn_pos
    rw [← Finset.add_sum_erase _ _ h0_mem, tsub_zero, hP.dpow_zero ha0, one_mul]
    have herase :
        ∑ x ∈ (Finset.range n).erase 0, hP.dpow x (a, 0) * hP.dpow (n - x) (0, b) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hkn : k ≠ n := ne_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
      exact hkill k (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp
        (Finset.mem_of_mem_erase hk)) n.lt_succ_self)) hk0 hkn
    rw [herase, add_zero, dpow_inl_eq hP hn ha, dpow_inr_eq hP hn hb]
    ext <;> simp

/-- Every divided power structure on `I.prod J` equals `prod (fstOfProd hP) (sndOfProd hP)`. -/
theorem eq_fstOfProd_prod_sndOfProd (hP : DividedPowers (I.prod J)) :
    hP = prod (fstOfProd hP) (sndOfProd hP) :=
  _root_.DividedPowers.ext _ _ fun n ⟨a, b⟩ hab ↦ by
    rw [dpow_eq_fstOfProd_sndOfProd_of_mem hP hab, prod_dpow_of_mem _ _ hab]

@[simp, grind =]
theorem fstOfProd_prod (hI : DividedPowers I) (hJ : DividedPowers J) :
    fstOfProd (prod hI hJ) = hI :=
  _root_.DividedPowers.ext _ _ fun n a ha ↦ by
    rw [fstOfProd_dpow_of_mem _ ha, prod_dpow_of_mem hI hJ ⟨ha, J.zero_mem⟩]

@[simp, grind =]
theorem sndOfProd_prod (hI : DividedPowers I) (hJ : DividedPowers J) :
    sndOfProd (prod hI hJ) = hJ :=
  _root_.DividedPowers.ext _ _ fun n b hb ↦ by
    rw [sndOfProd_dpow_of_mem _ hb, prod_dpow_of_mem hI hJ ⟨I.zero_mem, hb⟩]

/-- Classification of divided power structures on a binary product ideal: canonical equivalence
between divided power structures on `I.prod J` and pairs of divided power structures on `I` and on
`J`. -/
noncomputable def prodEquiv : DividedPowers (I.prod J) ≃ DividedPowers I × DividedPowers J where
  toFun hP := (fstOfProd hP, sndOfProd hP)
  invFun p := prod p.1 p.2
  left_inv hP := (eq_fstOfProd_prod_sndOfProd hP).symm
  right_inv p := Prod.ext (fstOfProd_prod p.1 p.2) (sndOfProd_prod p.1 p.2)

@[simp]
theorem prodEquiv_apply (hP : DividedPowers (I.prod J)) :
    prodEquiv hP = (fstOfProd hP, sndOfProd hP) := by
  rfl

@[simp]
theorem prodEquiv_symm_apply (p : DividedPowers I × DividedPowers J) :
    prodEquiv.symm p = prod p.1 p.2 := by
  rfl

end Classification

/-! ### 3. Arbitrary Indexed Products of Divided Power Ideals -/

section IndexedPi

variable {ι C : Type*} {A : ι → Type*} [∀ i, CommSemiring (A i)] [CommSemiring C]
  {I : ∀ i, Ideal (A i)} {K : Ideal C}

/-- Arbitrary indexed product divided power structure `∏ i, hI i` on `Ideal.pi I ⊆ ∀ i, A i`,
sending `x ∈ Ideal.pi I` coordinatewise to `fun i ↦ (hI i).dpow n (x i)` and elements outside
`Ideal.pi I` to `0`. -/
noncomputable def pi (hI : ∀ i, DividedPowers (I i)) : DividedPowers (Ideal.pi I) where
  dpow n x := @ite _ (x ∈ Ideal.pi I) (Classical.propDecidable _) (fun i ↦ (hI i).dpow n (x i)) 0
  dpow_null hx := ite_eq_right hx
  dpow_zero {x} hx := by
    rw [ite_eq_left hx]
    ext i
    exact (hI i).dpow_zero (hx i)
  dpow_one {x} hx := by
    rw [ite_eq_left hx]
    ext i
    exact (hI i).dpow_one (hx i)
  dpow_mem {n x} hn hx := by
    rw [ite_eq_left hx]
    intro i
    exact (hI i).dpow_mem hn (hx i)
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ Ideal.pi I := (Ideal.pi I).add_mem hx hy
    rw [ite_eq_left hxy]
    ext i
    rw [Pi.add_apply, (hI i).dpow_add (hx i) (hy i), Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.mul_apply, ite_eq_left hx, ite_eq_left hy]
  dpow_mul {n a x} hx := by
    have hax : a * x ∈ Ideal.pi I := (Ideal.pi I).mul_mem_left a hx
    rw [ite_eq_left hax, ite_eq_left hx]
    ext i
    exact (hI i).dpow_mul (hx i)
  mul_dpow {m n x} hx := by
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    ext i
    simpa using (hI i).mul_dpow (hx i)
  dpow_comp {m n x} hn hx := by
    have hnx : (fun i ↦ (hI i).dpow n (x i)) ∈ Ideal.pi I := fun i ↦ (hI i).dpow_mem hn (hx i)
    rw [ite_eq_left hx, ite_eq_left hnx, ite_eq_left hx]
    ext i
    simpa using (hI i).dpow_comp hn (hx i)

/-- Explicit piecewise formula for `(DividedPowers.pi hI).dpow`. -/
theorem pi_dpow_def (hI : ∀ i, DividedPowers (I i)) (n : ℕ) (x : ∀ i, A i) :
    (DividedPowers.pi hI).dpow n x =
      @ite _ (x ∈ Ideal.pi I) (Classical.propDecidable _) (fun i ↦ (hI i).dpow n (x i)) 0 := by
  rfl

@[simp, grind =]
theorem pi_dpow_of_mem (hI : ∀ i, DividedPowers (I i)) {n : ℕ} {x : ∀ i, A i}
    (hx : x ∈ Ideal.pi I) :
    (DividedPowers.pi hI).dpow n x = fun i ↦ (hI i).dpow n (x i) := by
  rw [pi_dpow_def, ite_eq_left hx]

@[simp, grind =]
theorem pi_dpow_apply_of_mem (hI : ∀ i, DividedPowers (I i)) {n : ℕ} {x : ∀ i, A i}
    (hx : x ∈ Ideal.pi I) (i : ι) :
    (DividedPowers.pi hI).dpow n x i = (hI i).dpow n (x i) := by
  rw [pi_dpow_of_mem hI hx]

@[simp, grind =]
theorem pi_dpow_of_notMem (hI : ∀ i, DividedPowers (I i)) {n : ℕ} {x : ∀ i, A i}
    (hx : x ∉ Ideal.pi I) :
    (DividedPowers.pi hI).dpow n x = 0 :=
  (DividedPowers.pi hI).dpow_null hx

/-- Every coordinate evaluation `Pi.evalRingHom A i : (∀ j, A j) →+* A i` is a divided power
morphism out of `DividedPowers.pi hI`. -/
theorem isDPMorphism_eval (hI : ∀ i, DividedPowers (I i)) (i : ι) :
    IsDPMorphism (DividedPowers.pi hI) (hI i) (Pi.evalRingHom A i) where
  ideal_comp := (Ideal.map_evalRingHom_pi i).le
  dpow_comp {n} x hx := by
    rw [pi_dpow_of_mem hI hx]
    rfl

/-- Bundled coordinate evaluation `DPMorphism (DividedPowers.pi hI) (hI i)`. -/
noncomputable def DPMorphism.eval (hI : ∀ i, DividedPowers (I i)) (i : ι) :
    DPMorphism (DividedPowers.pi hI) (hI i) :=
  DPMorphism.mk' (isDPMorphism_eval hI i)

@[simp, grind =]
theorem DPMorphism.eval_apply (hI : ∀ i, DividedPowers (I i)) (i : ι) (x : ∀ j, A j) :
    DPMorphism.eval hI i x = x i := by
  rfl

@[simp]
theorem DPMorphism.eval_toRingHom (hI : ∀ i, DividedPowers (I i)) (i : ι) :
    (DPMorphism.eval hI i).toRingHom = Pi.evalRingHom A i := by
  rfl

/-- Universal property of indexed product divided power ideals: `RingHom.pi f : C →+* ∀ i, A i`
is a divided power morphism into `DividedPowers.pi hI` if and only if every coordinate map `f i`
is a divided power morphism. -/
@[grind =]
theorem isDPMorphism_pi_iff (hK : DividedPowers K) (hI : ∀ i, DividedPowers (I i))
    (f : ∀ i, C →+* A i) :
    IsDPMorphism hK (DividedPowers.pi hI) (RingHom.pi f) ↔
      ∀ i, IsDPMorphism hK (hI i) (f i) := by
  refine ⟨fun h i ↦ ?_, fun hf ↦ ?_⟩
  · have hcomp : (Pi.evalRingHom A i).comp (RingHom.pi f) = f i := by
      ext c
      rfl
    exact hcomp ▸ (isDPMorphism_eval hI i).comp (hI i) h
  · refine ⟨?_, fun {n} c hc ↦ ?_⟩
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc i
      exact (hf i).ideal_comp (Ideal.mem_map_of_mem (f i) hc)
    · have hmem : RingHom.pi f c ∈ Ideal.pi I := fun i ↦
        (hf i).ideal_comp (Ideal.mem_map_of_mem (f i) hc)
      rw [pi_dpow_of_mem hI hmem]
      ext i
      exact (hf i).dpow_comp c hc

/-- Universal fan `DPMorphism hK (DividedPowers.pi hI)` of an indexed family of bundled divided
power morphisms. -/
noncomputable def DPMorphism.pi {hK : DividedPowers K} {hI : ∀ i, DividedPowers (I i)}
    (f : ∀ i, DPMorphism hK (hI i)) :
    DPMorphism hK (DividedPowers.pi hI) :=
  DPMorphism.mk' ((isDPMorphism_pi_iff hK hI (fun i ↦ (f i).toRingHom)).mpr
    (fun i ↦ (f i).isDPMorphism))

@[simp, grind =]
theorem DPMorphism.pi_apply {hK : DividedPowers K} {hI : ∀ i, DividedPowers (I i)}
    (f : ∀ i, DPMorphism hK (hI i)) (c : C) (i : ι) :
    DPMorphism.pi f c i = f i c := by
  rfl

@[simp]
theorem DPMorphism.pi_toRingHom {hK : DividedPowers K} {hI : ∀ i, DividedPowers (I i)}
    (f : ∀ i, DPMorphism hK (hI i)) :
    (DPMorphism.pi f).toRingHom = RingHom.pi (fun i ↦ (f i).toRingHom) := by
  rfl

@[simp, grind =]
theorem DPMorphism.eval_comp_pi {hK : DividedPowers K} {hI : ∀ i, DividedPowers (I i)}
    (f : ∀ i, DPMorphism hK (hI i)) (i : ι) :
    (DPMorphism.eval hI i).comp (DPMorphism.pi f) = f i := by
  ext c
  rfl

/-- Canonical bijection between bundled divided power morphisms into `DividedPowers.pi hI` and
indexed families of bundled divided power morphisms into the factors `hI i`. -/
noncomputable def DPMorphism.piEquiv (hK : DividedPowers K) (hI : ∀ i, DividedPowers (I i)) :
    DPMorphism hK (DividedPowers.pi hI) ≃ ∀ i, DPMorphism hK (hI i) where
  toFun φ i := (DPMorphism.eval hI i).comp φ
  invFun f := DPMorphism.pi f
  left_inv φ := by
    ext c
    rfl
  right_inv f := funext fun i ↦ DPMorphism.eval_comp_pi f i

@[simp]
theorem DPMorphism.piEquiv_apply (hK : DividedPowers K) (hI : ∀ i, DividedPowers (I i))
    (φ : DPMorphism hK (DividedPowers.pi hI)) (i : ι) :
    DPMorphism.piEquiv hK hI φ i = (DPMorphism.eval hI i).comp φ := by
  rfl

@[simp]
theorem DPMorphism.piEquiv_symm_apply (hK : DividedPowers K) (hI : ∀ i, DividedPowers (I i))
    (f : ∀ i, DPMorphism hK (hI i)) :
    (DPMorphism.piEquiv hK hI).symm f = DPMorphism.pi f := by
  rfl

end IndexedPi

end DividedPowers

/-! ### 4. Finitely Supported Box-Product Ideals and Sub-Divided-Power Stability -/

namespace Ideal

section BoxPi

variable {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]

/-- The finitely supported box-product ideal `⨁ i, I i ⊆ ∀ i, A i`, consisting of dependent tuples
`x : ∀ i, A i` such that `x i ∈ I i` for every `i` and `{i : ι | x i ≠ 0}` is finite (equivalently
`x.support.Finite` for non-dependent families). -/
def boxPi (I : ∀ i, Ideal (A i)) : Ideal (∀ i, A i) where
  carrier := {x : ∀ i, A i | (∀ i, x i ∈ I i) ∧ {i : ι | x i ≠ 0}.Finite}
  zero_mem' := ⟨fun i ↦ (I i).zero_mem,
    Set.finite_empty.subset fun i (hi : (0 : ∀ j, A j) i ≠ 0) ↦ False.elim (hi rfl)⟩
  add_mem' {x y} hx hy :=
    ⟨fun i ↦ (I i).add_mem (hx.1 i) (hy.1 i),
      (hx.2.union hy.2).subset fun i (hi : x i + y i ≠ 0) ↦ by
        by_cases hxi : x i = 0
        · exact Or.inr fun hyi ↦ hi (by rw [hxi, hyi, add_zero])
        · exact Or.inl hxi⟩
  smul_mem' a {x} hx :=
    ⟨fun i ↦ (I i).mul_mem_left (a i) (hx.1 i),
      hx.2.subset fun i (hi : a i * x i ≠ 0) hxi ↦ hi (by rw [hxi, mul_zero])⟩

/-- Carrier-level unfolding equation for `Ideal.boxPi`. -/
theorem boxPi_def (I : ∀ i, Ideal (A i)) :
    (boxPi I : Set (∀ i, A i)) = {x : ∀ i, A i | (∀ i, x i ∈ I i) ∧ {i : ι | x i ≠ 0}.Finite} := by
  rfl

@[simp, grind =]
theorem mem_boxPi {I : ∀ i, Ideal (A i)} {x : ∀ i, A i} :
    x ∈ boxPi I ↔ (∀ i, x i ∈ I i) ∧ {i : ι | x i ≠ 0}.Finite := by
  rfl

/-- For a non-dependent family `ι → R`, membership in `Ideal.boxPi` is equivalently expressed via
`Function.support`. -/
theorem mem_boxPi_const_iff {R : Type*} [Semiring R] {I : ι → Ideal R} {x : ι → R} :
    x ∈ boxPi I ↔ (∀ i, x i ∈ I i) ∧ x.support.Finite := by
  rfl

/-- The finitely supported box-product ideal is contained in the full product ideal `Ideal.pi I`. -/
theorem boxPi_le_pi (I : ∀ i, Ideal (A i)) : boxPi I ≤ Ideal.pi I :=
  fun _ hx ↦ (mem_boxPi.mp hx).1

/-- Over a finite index type `ι`, the finitely supported box-product ideal coincides with
`Ideal.pi I`. -/
@[simp]
theorem boxPi_eq_pi_of_finite [Finite ι] (I : ∀ i, Ideal (A i)) :
    boxPi I = Ideal.pi I := by
  ext x
  rw [mem_boxPi, Ideal.mem_pi]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, Set.toFinite {i : ι | x i ≠ 0}⟩⟩

end BoxPi

/-- Over `ι = ℕ`, `A _ = ℚ`, and `I _ = ⊤`, the finitely supported box-product ideal is strictly
contained in the full product ideal `Ideal.pi`. -/
theorem boxPi_nat_rat_top_lt_pi :
    boxPi (fun _ : ℕ ↦ (⊤ : Ideal ℚ)) < Ideal.pi (fun _ : ℕ ↦ (⊤ : Ideal ℚ)) := by
  refine lt_of_le_not_ge (boxPi_le_pi _) fun hge ↦ ?_
  have h1 : (1 : ℕ → ℚ) ∈ Ideal.pi (fun _ : ℕ ↦ (⊤ : Ideal ℚ)) := fun _ ↦ Submodule.mem_top
  have hmem := (mem_boxPi_const_iff.mp (hge h1)).2
  have hsupp : Function.support (1 : ℕ → ℚ) = Set.univ := by
    ext n
    simp
  exact Set.infinite_univ (hsupp ▸ hmem)

end Ideal

namespace DividedPowers

section BoxPiSubDP

variable {ι : Type*} {A : ι → Type*} [∀ i, CommSemiring (A i)] {I : ∀ i, Ideal (A i)}

/-- The finitely supported box-product ideal `Ideal.boxPi I` is a sub-divided-power ideal of
`DividedPowers.pi hI` because positive-degree divided powers vanish at `0` and therefore shrink
coordinate supports. -/
theorem isSubDPIdeal_boxPi (hI : ∀ i, DividedPowers (I i)) :
    (DividedPowers.pi hI).IsSubDPIdeal (Ideal.boxPi I) where
  isSubideal := Ideal.boxPi_le_pi I
  dpow_mem n hn {x} hx := by
    obtain ⟨hxI, hxfin⟩ := Ideal.mem_boxPi.mp hx
    exact Ideal.mem_boxPi.mpr ⟨(DividedPowers.pi hI).dpow_mem hn hxI,
      hxfin.subset fun i (hi : (DividedPowers.pi hI).dpow n x i ≠ 0) hxi ↦
        hi (by rw [pi_dpow_apply_of_mem hI hxI i, hxi, (hI i).dpow_eval_zero hn])⟩

/-- Bundled sub-divided-power ideal `Ideal.boxPi I` inside `DividedPowers.pi hI`. -/
noncomputable def SubDPIdeal.boxPi (hI : ∀ i, DividedPowers (I i)) :
    (DividedPowers.pi hI).SubDPIdeal :=
  SubDPIdeal.mk' (isSubDPIdeal_boxPi hI)

@[simp]
theorem SubDPIdeal.boxPi_carrier (hI : ∀ i, DividedPowers (I i)) :
    (SubDPIdeal.boxPi hI).carrier = Ideal.boxPi I := by
  rfl

@[simp, grind =]
theorem SubDPIdeal.mem_boxPi (hI : ∀ i, DividedPowers (I i)) (x : ∀ i, A i) :
    x ∈ SubDPIdeal.boxPi hI ↔ (∀ i, x i ∈ I i) ∧ {i : ι | x i ≠ 0}.Finite := by
  rfl

end BoxPiSubDP

/-! ### 5. Non-Vacuity Witnesses on Nontrivial Carriers -/

section Witnesses

/-- Positive and negative witnesses on the nontrivial carrier `ℚ × ℚ`:
`prod (RatAlgebra.dividedPowers ⊤) (RatAlgebra.dividedPowers ⊤)` admits the coordinate swap as a
nontrivial divided power morphism, whereas on `prod hQ (dividedPowersBot ℚ)` the coordinate swap
is a ring endomorphism of `ℚ × ℚ` that fails to be a divided power morphism. -/
theorem exists_isDPMorphism_and_not_isDPMorphism_rat_prod :
    let _ : DecidablePred (fun x : ℚ ↦ x ∈ (⊤ : Ideal ℚ)) := fun _ ↦ isTrue trivial
    let hQ : DividedPowers (⊤ : Ideal ℚ) := RatAlgebra.dividedPowers (⊤ : Ideal ℚ)
    let h0 : DividedPowers (⊥ : Ideal ℚ) := dividedPowersBot ℚ
    (∃ f : ℚ × ℚ →+* ℚ × ℚ, f ≠ RingHom.id (ℚ × ℚ) ∧
      IsDPMorphism (prod hQ hQ) (prod hQ hQ) f) ∧
    (∃ g : ℚ × ℚ →+* ℚ × ℚ, ¬ IsDPMorphism (prod hQ h0) (prod hQ h0) g) := by
  let _ : DecidablePred (fun x : ℚ ↦ x ∈ (⊤ : Ideal ℚ)) := fun _ ↦ isTrue trivial
  let hQ : DividedPowers (⊤ : Ideal ℚ) := RatAlgebra.dividedPowers (⊤ : Ideal ℚ)
  let swap : ℚ × ℚ →+* ℚ × ℚ := (RingHom.snd ℚ ℚ).prod (RingHom.fst ℚ ℚ)
  refine ⟨⟨swap, ?_, ?_⟩, ⟨swap, fun hg ↦ ?_⟩⟩
  · intro hid
    have h10 := congrArg (fun φ : ℚ × ℚ →+* ℚ × ℚ ↦ (φ (1, 0)).1) hid
    exact zero_ne_one h10
  · rw [isDPMorphism_prod_iff]
    exact ⟨isDPMorphism_snd hQ hQ, isDPMorphism_fst hQ hQ⟩
  · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ Ideal.prod (⊤ : Ideal ℚ) (⊥ : Ideal ℚ) :=
      (_root_.Ideal.mem_prod _ _).mpr ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have himg : ((0 : ℚ), (1 : ℚ)) ∈ Ideal.prod (⊤ : Ideal ℚ) (⊥ : Ideal ℚ) :=
      hg.ideal_comp (Ideal.mem_map_of_mem swap hmem)
    exact one_ne_zero (Ideal.mem_bot.mp himg.2)

end Witnesses

end DividedPowers

end PaperLib
