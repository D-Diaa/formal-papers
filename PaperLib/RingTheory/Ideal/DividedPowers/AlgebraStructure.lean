module

public import PaperLib.RingTheory.DividedPowerAlgebra.DividedPowers
public import PaperLib.RingTheory.Ideal.DividedPowers.Nilpotent
public import TauCeti.RingTheory.DividedPowerAlgebra.Homogeneous

import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower

/-!
# Graded Homogeneity, Pullback, Functoriality, and Modular Witnesses for Universal Divided Powers

Complementing `PaperLib.RingTheory.DividedPowerAlgebra.DividedPowers` — which constructs the
canonical unique divided power structure `DividedPowerAlgebra.dividedPowers R M` on
`augmentationIdeal R M`, proves right-exactness (`ker_map_eq_kerIdeal`, `ker_map_eq_span`), uniform
Bell composition (`dpow_dp`, `dpow_dp_one`, `dpow_embed`), functoriality (`isDPMorphism_map`), the
strong universal property (`dividedPowers_isDPMorphism_lift`, `dpMorphism`, `dpAlgHomEquiv`), and
the characteristic-`2` non-`IsDPMorphism` witness (`exists_algHom_not_isDPMorphism_charTwo`) — this
module establishes:

* pullback of divided power structures along injective semiring homomorphisms with exact preimage
  (`PaperLib.DividedPowers.ofInjectivePreimage`),
* augmentation-ideal surjectivity for surjective linear maps
  (`PaperLib.DividedPowerAlgebra.map_augmentationIdeal_eq`),
* graded homogeneity of `DividedPowerAlgebra.dividedPowers` on `homogeneousSubmodule`
  (`PaperLib.DividedPowerAlgebra.dividedPowers_dpow_mem_homogeneousSubmodule`),
* bundled `DPMorphism` functoriality (`PaperLib.DividedPowerAlgebra.dpMorphismMap`), and
* characteristic-`2` separation between ordinary square-zero vanishing and divided-power filtration
  non-nilpotence on `Γ_{𝔽₂}(𝔽₂)`.

## Main definitions

* `PaperLib.DividedPowers.ofInjectivePreimage`: pullback of divided power structures along
  injective semiring homomorphisms with exact preimage `∀ x, x ∈ I ↔ f x ∈ J`.
* `PaperLib.DividedPowerAlgebra.dpMorphismMap`: bundled `DPMorphism` associated to
  `DividedPowerAlgebra.map S f`.

## Main results

* `PaperLib.DividedPowers.ofInjectivePreimage_def`,
  `PaperLib.DividedPowers.ofInjectivePreimage_dpow_of_notMem`,
  `PaperLib.DividedPowers.map_ofInjectivePreimage_dpow`,
  `PaperLib.DividedPowers.isDPMorphism_ofInjectivePreimage`: definitional characterization,
  support outside `I`, evaluation along `f`, and `IsDPMorphism` compatibility for
  `PaperLib.DividedPowers.ofInjectivePreimage`.
* `PaperLib.DividedPowerAlgebra.map_augmentationIdeal_eq`: augmentation-ideal surjectivity for
  surjective `f : M →ₗ[R] N`.
* `PaperLib.DividedPowerAlgebra.dividedPowers_dpow_mem_homogeneousSubmodule`: graded homogeneity of
  `(dividedPowers R M).dpow` on positive-degree homogeneous submodules.
* `PaperLib.DividedPowerAlgebra.dpMorphismMap_def`,
  `PaperLib.DividedPowerAlgebra.dpMorphismMap_toRingHom`,
  `PaperLib.DividedPowerAlgebra.dpMorphismMap_apply`: definitional and coercion API for
  `PaperLib.DividedPowerAlgebra.dpMorphismMap`.
* `PaperLib.DividedPowerAlgebra.sq_eq_zero_of_mem_augmentationIdeal_zmod_two`,
  `PaperLib.DividedPowerAlgebra.dp_zmod_two_one_ne_zero`,
  `PaperLib.DividedPowerAlgebra.filtration_zmod_two_ne_bot`,
  `PaperLib.DividedPowerAlgebra.not_isNilpotent_dividedPowers_zmod_two`: modular separation and
  non-nilpotence witnesses over `ZMod 2`.

## References

* Pierre Berthelot and Arthur Ogus, *Notes on Crystalline Cohomology*,
  Princeton University Press (1978), Section 3.
* Norbert Roby, *Les Algèbres à Puissances Divisées*,
  Bulletin des Sciences Mathématiques (1965).
* The Stacks Project, Tags 07H4 and 07H5.
-/

public section

namespace PaperLib

namespace DividedPowers

open _root_.DividedPowers

section InjectivePreimage

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A} {J : Ideal B}

/-- Pullback of a divided power structure along an injective semiring homomorphism `f : A →+* B`
whose preimage of `J` equals `I` and under which `J`-divided powers of images of elements of `I`
lift to `A` (lying in `I` in positive degrees). Unlike `DividedPowers.ofInjective`, this does not
require `I.map f = J`, allowing torsion-free coefficient extensions such as `ℤ[T] →+* ℚ[T]`. -/
noncomputable def ofInjectivePreimage (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : ∀ x, x ∈ I ↔ f x ∈ J)
    (hmem : ∀ n : ℕ, ∀ {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ f y = hJ.dpow n (f x)) :
    DividedPowers I where
  dpow n x := @dite _ (x ∈ I) (Classical.propDecidable _) (fun hx ↦ (hmem n hx).choose) fun _ ↦ 0
  dpow_null {n x} hx := by simp [dite_eq_right hx]
  dpow_zero {x} hx := by
    apply hf
    rw [dite_eq_left hx, (hmem 0 hx).choose_spec.2, map_one, hJ.dpow_zero ((hIJ x).mp hx)]
  dpow_one {x} hx := by
    apply hf
    rw [dite_eq_left hx, (hmem 1 hx).choose_spec.2, hJ.dpow_one ((hIJ x).mp hx)]
  dpow_mem {n x} hn hx := by
    rw [dite_eq_left hx]
    exact (hmem n hx).choose_spec.1 hn
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ I := I.add_mem hx hy
    apply hf
    rw [dite_eq_left hxy, (hmem n hxy).choose_spec.2, map_add,
      hJ.dpow_add ((hIJ x).mp hx) ((hIJ y).mp hy), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, dite_eq_left hx, dite_eq_left hy,
      (hmem k.1 hx).choose_spec.2, (hmem k.2 hy).choose_spec.2]
  dpow_mul {n a x} hx := by
    have hax : a * x ∈ I := I.mul_mem_left a hx
    apply hf
    rw [dite_eq_left hax, (hmem n hax).choose_spec.2, map_mul,
      hJ.dpow_mul ((hIJ x).mp hx), map_mul, map_pow, dite_eq_left hx, (hmem n hx).choose_spec.2]
  mul_dpow {m n x} hx := by
    apply hf
    rw [map_mul, dite_eq_left hx, dite_eq_left hx,
      (hmem m hx).choose_spec.2, (hmem n hx).choose_spec.2,
      hJ.mul_dpow ((hIJ x).mp hx), map_mul, map_natCast, dite_eq_left hx,
      (hmem (m + n) hx).choose_spec.2]
  dpow_comp {m n x} hn hx := by
    apply hf
    rw [dite_eq_left hx]
    have hnx : (hmem n hx).choose ∈ I := (hmem n hx).choose_spec.1 hn
    rw [dite_eq_left hnx, (hmem m hnx).choose_spec.2, (hmem n hx).choose_spec.2,
      hJ.dpow_comp hn ((hIJ x).mp hx), map_mul, map_natCast, dite_eq_left hx,
      (hmem (m * n) hx).choose_spec.2]

/-- Explicit piecewise formula for `(ofInjectivePreimage f hf hJ hIJ hmem).dpow`. -/
theorem ofInjectivePreimage_def (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : ∀ x, x ∈ I ↔ f x ∈ J)
    (hmem : ∀ n : ℕ, ∀ {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ f y = hJ.dpow n (f x))
    (n : ℕ) (x : A) :
    (ofInjectivePreimage f hf hJ hIJ hmem).dpow n x =
      @dite _ (x ∈ I) (Classical.propDecidable _) (fun hx ↦ (hmem n hx).choose) fun _ ↦ 0 := by
  rfl

/-- Outside `I`, `ofInjectivePreimage` evaluates to `0`. -/
theorem ofInjectivePreimage_dpow_of_notMem (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : ∀ x, x ∈ I ↔ f x ∈ J)
    (hmem : ∀ n : ℕ, ∀ {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ f y = hJ.dpow n (f x))
    (n : ℕ) {x : A} (hx : x ∉ I) :
    (ofInjectivePreimage f hf hJ hIJ hmem).dpow n x = 0 :=
  (ofInjectivePreimage f hf hJ hIJ hmem).dpow_null hx

/-- On `I`, applying `f` to `ofInjectivePreimage` recovers `hJ.dpow n (f x)`. -/
@[grind =]
theorem map_ofInjectivePreimage_dpow (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : ∀ x, x ∈ I ↔ f x ∈ J)
    (hmem : ∀ n : ℕ, ∀ {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ f y = hJ.dpow n (f x))
    (n : ℕ) {x : A} (hx : x ∈ I) :
    f ((ofInjectivePreimage f hf hJ hIJ hmem).dpow n x) = hJ.dpow n (f x) := by
  rw [ofInjectivePreimage_def, dite_eq_left hx, (hmem n hx).choose_spec.2]

/-- The injective homomorphism `f : A →+* B` is a divided power morphism out of
`ofInjectivePreimage f hf hJ hIJ hmem`. -/
theorem isDPMorphism_ofInjectivePreimage (f : A →+* B) (hf : Function.Injective f)
    (hJ : DividedPowers J) (hIJ : ∀ x, x ∈ I ↔ f x ∈ J)
    (hmem : ∀ n : ℕ, ∀ {x : A}, x ∈ I → ∃ y : A, (n ≠ 0 → y ∈ I) ∧ f y = hJ.dpow n (f x)) :
    (ofInjectivePreimage f hf hJ hIJ hmem).IsDPMorphism hJ f where
  ideal_comp := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hIJ x).mp hx
  dpow_comp {n} _ ha := (map_ofInjectivePreimage_dpow f hf hJ hIJ hmem n ha).symm

end InjectivePreimage

end DividedPowers

namespace DividedPowerAlgebra

open _root_.DividedPowerAlgebra

section SurjectiveAugmentation

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A surjective `R`-linear map `f : M →ₗ[R] N` maps the augmentation ideal of `Γ_R(M)` onto the
augmentation ideal of `Γ_R(N)`. -/
theorem map_augmentationIdeal_eq {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Ideal.map (map R f).toRingHom (augmentationIdeal R M) = augmentationIdeal R N := by
  rw [augmentationIdeal_eq_span, augmentationIdeal_eq_span, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨n, m, hn, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨n, f m, hn, (map_apply_dp ..).symm⟩
  · rw [Ideal.span_le]
    rintro _ ⟨n, y, hn, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact Ideal.subset_span ⟨dp R n x, ⟨n, x, hn, rfl⟩, map_apply_dp ..⟩

end SurjectiveAugmentation

section Homogeneity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem homogeneousSubmodule_le_augmentationIdeal {d : ℕ} (hd : d ≠ 0) :
    (homogeneousSubmodule (R := R) (M := M) d).toAddSubmonoid ≤
      (augmentationIdeal R M).toAddSubmonoid := by
  intro z hz
  induction hz using homogeneousSubmodule_induction with
  | prod_dp l hl =>
      have hex : ∃ nm ∈ l, nm.1 ≠ 0 := by
        by_contra! hall
        have h0 : (l.map Prod.fst).sum = 0 :=
          List.sum_eq_zero fun k hk ↦ by
            obtain ⟨nm, hnm, rfl⟩ := List.mem_map.mp hk
            exact hall nm hnm
        exact hd (hl.symm.trans h0)
      obtain ⟨nm₀, hnm₀, hn₀⟩ := hex
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hnm₀
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      exact (augmentationIdeal R M).mul_mem_left _
        ((augmentationIdeal R M).mul_mem_right _ (dp_mem_augmentationIdeal hn₀ nm₀.2))
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact (augmentationIdeal R M).add_mem hx hy
  | smul r x _ hx =>
      rw [Algebra.smul_def]
      exact (augmentationIdeal R M).mul_mem_left _ hx

private theorem prod_dp_dpow_mem_homogeneousSubmodule :
    ∀ (l : List (ℕ × M)), (l.map Prod.fst).sum ≠ 0 →
      ∀ n : ℕ,
        (dividedPowers R M).dpow n (l.map fun nm ↦ dp R nm.1 nm.2).prod ∈
          homogeneousSubmodule (R := R) (M := M) (n * (l.map Prod.fst).sum)
  | [], hsum, _ => (hsum rfl).elim
  | (0, m) :: l, hsum, n => by
      simp only [List.map_cons, List.sum_cons, zero_add, List.prod_cons, dp_zero, one_mul] at hsum ⊢
      exact prod_dp_dpow_mem_homogeneousSubmodule l hsum n
  | (k + 1, m) :: l, _, n => by
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      set w := (l.map fun nm ↦ dp R nm.1 nm.2).prod
      have hw_hom : w ∈ homogeneousSubmodule (R := R) (M := M) (l.map Prod.fst).sum :=
        prod_dp_mem_homogeneousSubmodule l
      have hw_pow : w ^ n ∈ homogeneousSubmodule (R := R) (M := M) (n * (l.map Prod.fst).sum) := by
        simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n hw_hom
      rw [mul_comm (dp R (k + 1) m) w,
        (dividedPowers R M).dpow_mul (dp_mem_augmentationIdeal hk m),
        dpow_dp hk n m, mul_add, add_comm (n * (k + 1))]
      refine mul_mem_homogeneousSubmodule hw_pow ?_
      exact Submodule.smul_of_tower_mem _ (Nat.uniformBell n (k + 1))
        (dp_mem_homogeneousSubmodule (n * (k + 1)) m)

/-- Graded homogeneity of the canonical divided power operations on `augmentationIdeal R M`: if `z`
is homogeneous of positive degree `d ≠ 0`, then `(dividedPowers R M).dpow n z` is homogeneous of
degree `n * d` for every `n : ℕ`. -/
theorem dividedPowers_dpow_mem_homogeneousSubmodule {d : ℕ} (hd : d ≠ 0) (n : ℕ)
    {z : DividedPowerAlgebra R M} (hz : z ∈ homogeneousSubmodule (R := R) (M := M) d) :
    (dividedPowers R M).dpow n z ∈ homogeneousSubmodule (R := R) (M := M) (n * d) := by
  have hmem_aug : ∀ {w : DividedPowerAlgebra R M},
      w ∈ homogeneousSubmodule (R := R) (M := M) d → w ∈ augmentationIdeal R M :=
    fun hw ↦ homogeneousSubmodule_le_augmentationIdeal hd hw
  induction hz using homogeneousSubmodule_induction generalizing n with
  | prod_dp l hl =>
      subst hl
      exact prod_dp_dpow_mem_homogeneousSubmodule l hd n
  | zero =>
      rcases eq_or_ne n 0 with rfl | hn
      · rw [(dividedPowers R M).dpow_zero (Submodule.zero_mem _), zero_mul]
        exact one_mem_homogeneousSubmodule
      · rw [(dividedPowers R M).dpow_eval_zero hn]
        exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
      rw [(dividedPowers R M).dpow_add (hmem_aug hx) (hmem_aug hy)]
      refine Submodule.sum_mem _ fun uv huv ↦ ?_
      have hsum : uv.1 * d + uv.2 * d = n * d := by
        rw [← add_mul, Finset.mem_antidiagonal.mp huv]
      exact hsum ▸ mul_mem_homogeneousSubmodule (ihx uv.1) (ihy uv.2)
  | smul r x hx ihx =>
      rw [Algebra.smul_def, (dividedPowers R M).dpow_mul (hmem_aug hx),
        ← map_pow, ← Algebra.smul_def]
      exact Submodule.smul_mem _ (r ^ n) (ihx n)

end Homogeneity

section MapFunctoriality

variable {R M S N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

variable (S) in
/-- Bundled `DPMorphism` associated to an `R`-linear map `f : M →ₗ[R] N`. -/
noncomputable def dpMorphismMap (f : M →ₗ[R] N) :
    _root_.DividedPowers.DPMorphism (dividedPowers R M) (dividedPowers S N) :=
  _root_.DividedPowers.DPMorphism.mk' (isDPMorphism_map f)

/-- Definitional characterization of `PaperLib.DividedPowerAlgebra.dpMorphismMap S f`. -/
theorem dpMorphismMap_def (f : M →ₗ[R] N) :
    dpMorphismMap S f = _root_.DividedPowers.DPMorphism.mk' (isDPMorphism_map f) := by
  rfl

/-- Underlying ring homomorphism of `PaperLib.DividedPowerAlgebra.dpMorphismMap S f`. -/
@[simp, grind =]
theorem dpMorphismMap_toRingHom (f : M →ₗ[R] N) :
    (dpMorphismMap S f).toRingHom = (map S f).toRingHom := by
  rfl

@[simp, grind =]
theorem dpMorphismMap_apply (f : M →ₗ[R] N) (z : DividedPowerAlgebra R M) :
    dpMorphismMap S f z = map S f z := by
  rfl

end MapFunctoriality

section CharTwoWitnesses

/-- Every element `z` in the augmentation ideal of `Γ_{𝔽₂}(𝔽₂)` squares to zero. -/
theorem sq_eq_zero_of_mem_augmentationIdeal_zmod_two
    {z : DividedPowerAlgebra (ZMod 2) (ZMod 2)}
    (hz : z ∈ augmentationIdeal (ZMod 2) (ZMod 2)) :
    z ^ 2 = 0 := by
  rw [← (dividedPowers (ZMod 2) (ZMod 2)).factorial_mul_dpow_eq_pow hz]
  have h2 : ((Nat.factorial 2 : ℕ) : DividedPowerAlgebra (ZMod 2) (ZMod 2)) = 0 := by
    have h2z : ((Nat.factorial 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [← map_natCast (algebraMap (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2))), h2z, map_zero]
  rw [h2, zero_mul]

/-- Despite `z ^ 2 = 0` on the augmentation ideal of `Γ_{𝔽₂}(𝔽₂)`, every generator
`dp (ZMod 2) m 1` (`m : ℕ`) is nonzero. -/
theorem dp_zmod_two_one_ne_zero (m : ℕ) :
    dp (ZMod 2) m (1 : ZMod 2) ≠ 0 := by
  intro h0
  have hmem := dp_mem_homogeneousSubmodule (R := ZMod 2) m (1 : ZMod 2)
  have hsub : (⟨dp (ZMod 2) m 1, hmem⟩ :
      homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) m) = 0 :=
    Subtype.ext h0
  let ev : homogeneousSubmodule (R := ZMod 2) (M := ZMod 2) m →ₗ[ZMod 2] ZMod 2 :=
    (PiTensorProduct.constantBaseRingEquiv (Fin m) (ZMod 2)).toLinearMap.comp (toTensorPower m)
  have hev1 : ev ⟨dp (ZMod 2) m 1, hmem⟩ = 1 := by
    simp [ev]
  rw [hsub, map_zero] at hev1
  exact zero_ne_one hev1

/-- Separation from ordinary nilpotence in characteristic `2`: although every element in
`augmentationIdeal (ZMod 2) (ZMod 2)` squares to zero, no divided power filtration stage
`PaperLib.DividedPowers.filtration (dividedPowers (ZMod 2) (ZMod 2)) m` vanishes for any
`m : ℕ`. -/
theorem filtration_zmod_two_ne_bot (m : ℕ) :
    DividedPowers.filtration (dividedPowers (ZMod 2) (ZMod 2)) m ≠ ⊥ := by
  intro hbot
  have h1 : dp (ZMod 2) 1 (1 : ZMod 2) ∈ augmentationIdeal (ZMod 2) (ZMod 2) :=
    dp_mem_augmentationIdeal one_ne_zero (1 : ZMod 2)
  have hmem : (dividedPowers (ZMod 2) (ZMod 2)).dpow m (dp (ZMod 2) 1 (1 : ZMod 2)) ∈
      DividedPowers.filtration (dividedPowers (ZMod 2) (ZMod 2)) m :=
    DividedPowers.dpow_mem_filtration (dividedPowers (ZMod 2) (ZMod 2)) le_rfl h1
  rw [dpow_dp_one, hbot, Ideal.mem_bot] at hmem
  exact dp_zmod_two_one_ne_zero m hmem

/-- The canonical divided power structure on `augmentationIdeal (ZMod 2) (ZMod 2)` is not
divided-power nilpotent. -/
theorem not_isNilpotent_dividedPowers_zmod_two :
    ¬ DividedPowers.IsNilpotent (dividedPowers (ZMod 2) (ZMod 2)) := by
  rintro ⟨m, _, hm⟩
  exact filtration_zmod_two_ne_bot m hm

end CharTwoWitnesses

end DividedPowerAlgebra

end PaperLib
