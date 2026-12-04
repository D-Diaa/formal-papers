module

public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import TauCeti.RingTheory.DividedPowerAlgebra.Augmentation

import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift

/-!
# Sub-Divided-Power Closure and Canonical Augmentation Divided Powers

For any commutative ring `Γ` equipped with a divided-power ideal `(I, hI)` and any ideal `K₀`,
this module constructs the minimal sub-divided-power closure `DividedPowers.dpClosureIdeal hI K₀`
(`K₀ ⊔ Span_DP(K₀ ⊓ I)`) and the descended divided-power structure
`DividedPowers.dpClosureQuotientDividedPowers hI K₀` on `I.map (Ideal.Quotient.mk _)`.

For any commutative ring `R` and `R`-module `M`, this module then constructs the canonical
divided-power structure `DividedPowerAlgebra.augmentationDividedPowers R M` on
`augmentationIdeal R M`, governed on positive generators `dp R n m` (`n ≠ 0`) by uniform Bell
numbers `Nat.uniformBell k n`, and proves its uniqueness, functoriality, and strong universal
bijection with `R`-linear maps `M →ₗ[R] L`.

## Main declarations

- `DividedPowers.dpClosureIdeal`, `DividedPowers.dpClosureIdeal_inf_eq`,
  `DividedPowers.isSubDPIdeal_dpClosureIdeal_inf`, `DividedPowers.dpClosureIdeal_le`,
  `DividedPowers.dpClosureIdeal_le_ker`, `DividedPowers.dpClosureQuotientDividedPowers`,
  `DividedPowers.isDPMorphism_quotient_mk_dpClosureIdeal`,
  `DividedPowers.dpClosureQuotientDividedPowers_unique`: sub-divided-power closure
  `K₀ ⊔ Span_DP(K₀ ⊓ I)` of an ideal `K₀` and quotient descent.
- `DividedPowerAlgebra.pow_dp_eq_factorial_mul_uniformBell`,
  `DividedPowerAlgebra.augmentationDividedPowers`,
  `DividedPowerAlgebra.augmentationDividedPowers_dp`,
  `DividedPowerAlgebra.augmentationDividedPowers_dp_one`,
  `DividedPowerAlgebra.augmentationDividedPowers_embed`,
  `DividedPowerAlgebra.augmentationDividedPowers_unique`: canonical divided-power structure on
  `augmentationIdeal R M` and uniqueness from degree-one generator values.
- `DividedPowerAlgebra.augmentationDividedPowers_isDPMorphism_map`,
  `DividedPowerAlgebra.mapDPMorphism`, `DividedPowerAlgebra.isDPMorphism_lift`,
  `DividedPowerAlgebra.embed_mem_of_isDPMorphism`,
  `DividedPowerAlgebra.eq_lift_of_isDPMorphism`, `DividedPowerAlgebra.dpMorphismEquiv`:
  functoriality of `DividedPowerAlgebra.map` and strong universal equivalence between
  divided-power `R`-algebra morphisms `Γ_R(M) → C` and `M →ₗ[R] L`.
-/

public section

open scoped Nat

namespace DividedPowers

section Closure
variable {Γ : Type*} [CommRing Γ] {I : Ideal Γ} (hI : DividedPowers I) (K₀ : Ideal Γ)

/-- Given `(I, hI)` on `Γ` and `K₀ : Ideal Γ`, `dpClosureIdeal hI K₀` is `K₀ ⊔ Span_DP(K₀ ⊓ I)`. -/
noncomputable def dpClosureIdeal : Ideal Γ :=
  K₀ ⊔ (SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).carrier

/-- Definitional expansion of `dpClosureIdeal hI K₀` as `K₀ ⊔ Span_DP(K₀ ⊓ I)`. -/
theorem dpClosureIdeal_def :
    dpClosureIdeal hI K₀ = K₀ ⊔ (SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).carrier := by rfl

/-- The ideal `K₀` is contained in its sub-divided-power closure `dpClosureIdeal hI K₀`. -/
theorem le_dpClosureIdeal : K₀ ≤ dpClosureIdeal hI K₀ := le_sup_left

private lemma inf_le_span_inf : K₀ ⊓ I ≤ (SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).carrier :=
  fun x hx ↦ by
    rw [SubDPIdeal.span_carrier_eq_dpow_span hI (SetLike.coe_subset_coe.mpr inf_le_right)]
    exact Ideal.subset_span ⟨1, one_ne_zero, x, hx, (hI.dpow_one hx.2).symm⟩

/-- Intersecting `dpClosureIdeal hI K₀` with `I` recovers `Span_DP(K₀ ⊓ I)`. -/
theorem dpClosureIdeal_inf_eq :
    dpClosureIdeal hI K₀ ⊓ I = (SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).carrier := by
  refine le_antisymm ?_ (le_inf le_sup_right (SubDPIdeal.span hI _).isSubideal)
  rintro z ⟨hzK, hzI⟩; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hzK
  have huI : u ∈ I := by
    simpa only [add_sub_cancel_right] using
      I.sub_mem hzI ((SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).isSubideal hv)
  exact Ideal.add_mem _ (inf_le_span_inf hI K₀ ⟨hu, huI⟩) hv

/-- The intersection `dpClosureIdeal hI K₀ ⊓ I` is a sub-divided-power ideal of `(I, hI)`. -/
theorem isSubDPIdeal_dpClosureIdeal_inf : hI.IsSubDPIdeal (dpClosureIdeal hI K₀ ⊓ I) := by
  rw [dpClosureIdeal_inf_eq]; exact (SubDPIdeal.span hI (↑(K₀ ⊓ I) : Set Γ)).toIsSubDPIdeal

/-- Any ideal `M ≥ K₀` with `M ⊓ I` a sub-divided-power ideal contains `dpClosureIdeal hI K₀`. -/
theorem dpClosureIdeal_le {M : Ideal Γ} (hKM : K₀ ≤ M) (hMI : hI.IsSubDPIdeal (M ⊓ I)) :
    dpClosureIdeal hI K₀ ≤ M := by
  refine sup_le hKM ?_
  rw [SubDPIdeal.span_carrier_eq_dpow_span hI (SetLike.coe_subset_coe.mpr inf_le_right),
    Ideal.span_le]
  rintro _ ⟨n, hn, x, hx, rfl⟩; exact (hMI.dpow_mem n hn ⟨hKM hx.1, hx.2⟩).1

/-- Any divided-power morphism vanishing on `K₀` vanishes on `dpClosureIdeal hI K₀`. -/
theorem dpClosureIdeal_le_ker {C : Type*} [CommRing C] {L : Ideal C} (hL : DividedPowers L)
    {f : Γ →+* C} (hf : hI.IsDPMorphism hL f) (hKf : K₀ ≤ RingHom.ker f) :
    dpClosureIdeal hI K₀ ≤ RingHom.ker f :=
  dpClosureIdeal_le hI K₀ hKf (hI.isSubDPIdeal_ker hL hf)

/-- The descended divided-power structure on the image of `I` in `Γ ⧸ dpClosureIdeal hI K₀`. -/
noncomputable def dpClosureQuotientDividedPowers :
    DividedPowers (I.map (Ideal.Quotient.mk (dpClosureIdeal hI K₀))) :=
  DividedPowers.Quotient.dividedPowers hI (isSubDPIdeal_dpClosureIdeal_inf hI K₀)

/-- Evaluating `dpClosureQuotientDividedPowers hI K₀` on a quotient class `mk _ z` (`z ∈ I`)
agrees with the quotient image of `hI.dpow n z`. -/
@[simp, grind =]
theorem dpClosureQuotientDividedPowers_dpow_mk {z : Γ} (hz : z ∈ I) (n : ℕ) :
    (dpClosureQuotientDividedPowers hI K₀).dpow n (Ideal.Quotient.mk (dpClosureIdeal hI K₀) z) =
      Ideal.Quotient.mk (dpClosureIdeal hI K₀) (hI.dpow n z) :=
  DividedPowers.Quotient.dpow_apply hI (isSubDPIdeal_dpClosureIdeal_inf hI K₀) hz

/-- The quotient homomorphism `Γ →+* Γ ⧸ dpClosureIdeal hI K₀` is a divided-power morphism. -/
theorem isDPMorphism_quotient_mk_dpClosureIdeal :
    hI.IsDPMorphism (dpClosureQuotientDividedPowers hI K₀)
      (Ideal.Quotient.mk (dpClosureIdeal hI K₀)) :=
  DividedPowers.Quotient.isDPMorphism hI (isSubDPIdeal_dpClosureIdeal_inf hI K₀)

/-- Uniqueness of the descended divided-power structure on `I.map (Ideal.Quotient.mk _)`. -/
theorem dpClosureQuotientDividedPowers_unique
    (hQ : DividedPowers (I.map (Ideal.Quotient.mk (dpClosureIdeal hI K₀))))
    (hmk : hI.IsDPMorphism hQ (Ideal.Quotient.mk (dpClosureIdeal hI K₀))) :
    hQ = dpClosureQuotientDividedPowers hI K₀ :=
  DividedPowers.Quotient.dividedPowers_unique hI (isSubDPIdeal_dpClosureIdeal_inf hI K₀) hQ hmk

end Closure

end DividedPowers

namespace DividedPowerAlgebra

section AugmentationConstruction

private lemma factorial_mul_uniformBell_succ {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    k ! * Nat.uniformBell k n * (k * n + n).choose (k * n) =
      (k + 1)! * Nat.uniformBell (k + 1) n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos n.factorial_pos (n := k + 1))
  calc
    k ! * Nat.uniformBell k n * (k * n + n).choose (k * n) * n ! ^ (k + 1)
      = (Nat.uniformBell k n * n ! ^ k * k !) * ((k * n + n).choose n * n !) := by
        rw [pow_succ, Nat.choose_symm_add]; ring
    _ = ((k + 1) * n)! := by
      have hcomm : (k * n)! * ((k * n + n).choose n * n !) =
          (k * n + n).choose n * (k * n)! * n ! := by ring
      rw [Nat.uniformBell_mul_eq k hn, hcomm, Nat.add_choose_mul_factorial_mul_factorial,
        Nat.succ_mul]
    _ = (k + 1)! * Nat.uniformBell (k + 1) n * n ! ^ (k + 1) := by
      rw [← Nat.uniformBell_mul_eq (k + 1) hn]; ring

/-- In any divided-power algebra, `(dp R n m) ^ k = (k ! * Nat.uniformBell k n) • dp R (k * n) m`
for `n ≠ 0` and `k : ℕ`. -/
theorem pow_dp_eq_factorial_mul_uniformBell {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (hn : n ≠ 0) (m : M) (k : ℕ) :
    (dp R n m) ^ k = (k ! * Nat.uniformBell k n) • dp R (k * n) m := by
  induction k with
  | zero => simp [Nat.uniformBell_zero_left, dp_zero]
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, dp_mul, smul_smul, factorial_mul_uniformBell_succ hn k,
      Nat.succ_mul]

private noncomputable def dividedPowersOfNatTorsionFree {Γ : Type*} [CommSemiring Γ] (I : Ideal Γ)
    (htf : ∀ {c : ℕ}, c ≠ 0 → ∀ {x y : Γ}, (c : Γ) * x = (c : Γ) * y → x = y)
    (hdiv : ∀ (k : ℕ) {z : Γ}, z ∈ I → ∃ y : Γ, (k ≠ 0 → y ∈ I) ∧ (k ! : Γ) * y = z ^ k) :
    DividedPowers I := by
  classical
  let dpowFun : ℕ → Γ → Γ := fun k z ↦ if hz : z ∈ I then Exists.choose (hdiv k hz) else 0
  have hmem : ∀ {k : ℕ} (hk : k ≠ 0) {z : Γ} (hz : z ∈ I), dpowFun k z ∈ I :=
    fun {k} hk {z} hz ↦ by
      dsimp only [dpowFun]; rw [dite_eq_left hz]; exact (Exists.choose_spec (hdiv k hz)).1 hk
  have heq : ∀ (k : ℕ) {z : Γ} (hz : z ∈ I), (k ! : Γ) * dpowFun k z = z ^ k :=
    fun k {z} hz ↦ by
      dsimp only [dpowFun]; rw [dite_eq_left hz]; exact (Exists.choose_spec (hdiv k hz)).2
  have hzero : ∀ {z : Γ} (hz : z ∈ I), dpowFun 0 z = 1 := fun {z} hz ↦ htf (Nat.factorial_ne_zero 0)
    (by rw [heq 0 hz, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one])
  refine
    { dpow := dpowFun, dpow_null := fun {_} {_} hz ↦ dite_eq_right hz
      dpow_zero := fun {_} hz ↦ hzero hz
      dpow_one := fun hz ↦ htf (Nat.factorial_ne_zero 1)
        (by rw [heq 1 hz, Nat.factorial_one, Nat.cast_one, pow_one, one_mul])
      dpow_mem := fun hk hz ↦ hmem hk hz
      dpow_add := fun {n x y} hx hy ↦ htf (Nat.factorial_ne_zero n) <| by
        rw [heq n (I.add_mem hx hy), Commute.add_pow' (Commute.all x y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hfac : (n ! : Γ) = (n.choose ab.1 : Γ) * (ab.1 ! : Γ) * (ab.2 ! : Γ) := by
          rw [← Finset.mem_antidiagonal.mp hab]; norm_cast
          rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
        rw [nsmul_eq_mul, hfac, ← heq ab.1 hx, ← heq ab.2 hy]; ring
      dpow_mul := fun {n a x} hx ↦ htf (Nat.factorial_ne_zero n) <| by
        rw [heq n (I.mul_mem_left a hx), mul_pow, ← mul_assoc, mul_comm (n ! : Γ) (a ^ n),
          mul_assoc, heq n hx]
      mul_dpow := fun {m n x} hx ↦
        htf (mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n)) <| by
          have hfac : ((m ! * n ! : ℕ) : Γ) * ((m + n).choose m : Γ) = ((m + n)! : Γ) := by
            norm_cast; rw [Nat.choose_symm_add, mul_comm (m ! * n !), ← mul_assoc,
              Nat.add_choose_mul_factorial_mul_factorial]
          calc ((m ! * n ! : ℕ) : Γ) * (dpowFun m x * dpowFun n x)
              = ((m ! : Γ) * dpowFun m x) * ((n ! : Γ) * dpowFun n x) := by push_cast; ring
            _ = ((m + n)! : Γ) * dpowFun (m + n) x := by
              rw [heq m hx, heq n hx, ← pow_add, heq (m + n) hx]
            _ = ((m ! * n ! : ℕ) : Γ) * (((m + n).choose m : Γ) * dpowFun (m + n) x) := by
              rw [← mul_assoc, hfac]
      dpow_comp := fun {m n x} hn hx ↦
        htf (mul_ne_zero (pow_ne_zero m (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero m)) <| by
          rcases eq_or_ne m 0 with rfl | hm
          · rw [hzero (hmem hn hx), zero_mul, hzero hx, Nat.uniformBell_zero_left, Nat.cast_one,
              mul_one, mul_one, mul_one]
          · calc ((n ! ^ m * m ! : ℕ) : Γ) * dpowFun m (dpowFun n x)
                = ((n ! : Γ) * dpowFun n x) ^ m := by
                  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, heq m (hmem hn hx), mul_pow]
              _ = ((m * n)! : Γ) * dpowFun (m * n) x := by
                rw [heq n hx, ← pow_mul, mul_comm, heq (m * n) hx]
              _ = ((n ! ^ m * m ! : ℕ) : Γ) * ((Nat.uniformBell m n : Γ) * dpowFun (m * n) x) := by
                rw [← Nat.uniformBell_mul_eq m hn]; push_cast; ring }

private lemma nat_torsion_free_free_mvPolynomial (R : Type*) {F : Type*}
    [AddCommGroup F] [Module (MvPolynomial R ℤ) F] [Module.Free (MvPolynomial R ℤ) F]
    {c : ℕ} (hc : c ≠ 0) {x y : DividedPowerAlgebra (MvPolynomial R ℤ) F}
    (hxy : (c : DividedPowerAlgebra (MvPolynomial R ℤ) F) * x =
      (c : DividedPowerAlgebra (MvPolynomial R ℤ) F) * y) : x = y := by
  let P := MvPolynomial R ℤ
  have hcsmul : c • x = c • y := by rwa [nsmul_eq_mul, nsmul_eq_mul]
  apply (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := P) (M := F))).injective
  ext d : 1
  have hdec : ∀ w : DividedPowerAlgebra P F,
      DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := P) (M := F)) w d =
        homogeneousProj P F d w := fun w ↦ by rw [homogeneousProj_apply]; rfl
  rw [hdec x, hdec y]
  let bN := Module.Free.chooseBasis P (homogeneousSubmodule (R := P) (M := F) d)
  apply bN.repr.injective; ext i : 1
  apply MvPolynomial.ext; intro μ
  rw [← MvPolynomial.lcoeff_apply ℤ μ, ← MvPolynomial.lcoeff_apply ℤ μ]
  have hproj : c • homogeneousProj P F d x = c • homogeneousProj P F d y := by
    rw [← map_nsmul (homogeneousProj P F d), ← map_nsmul (homogeneousProj P F d), hcsmul]
  have hrepr_nsmul : ∀ (n : ℕ) u, n • bN.repr u = bN.repr (n • u) := fun n u ↦ by
    induction n with
    | zero => rw [zero_smul, zero_smul, bN.repr.map_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, bN.repr.map_add, ih]
  have hcoord : c • bN.repr (homogeneousProj P F d x) i =
      c • bN.repr (homogeneousProj P F d y) i := by
    rw [← Finsupp.nsmul_apply, ← Finsupp.nsmul_apply, hrepr_nsmul, hrepr_nsmul, hproj]
  have hcoeff : (c : ℤ) * MvPolynomial.lcoeff ℤ μ (bN.repr (homogeneousProj P F d x) i) =
      (c : ℤ) * MvPolynomial.lcoeff ℤ μ (bN.repr (homogeneousProj P F d y) i) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul (MvPolynomial.lcoeff ℤ μ),
      ← map_nsmul (MvPolynomial.lcoeff ℤ μ), hcoord]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc) hcoeff

private lemma exists_factorial_div_free (R : Type*) {F : Type*}
    [AddCommGroup F] [Module (MvPolynomial R ℤ) F] (k : ℕ)
    {z : DividedPowerAlgebra (MvPolynomial R ℤ) F}
    (hz : z ∈ augmentationIdeal (MvPolynomial R ℤ) F) :
    ∃ y : DividedPowerAlgebra (MvPolynomial R ℤ) F,
      (k ≠ 0 → y ∈ augmentationIdeal (MvPolynomial R ℤ) F) ∧
      (k ! : DividedPowerAlgebra (MvPolynomial R ℤ) F) * y = z ^ k := by
  let P := MvPolynomial R ℤ
  let Γ := DividedPowerAlgebra P F
  let I := augmentationIdeal P F
  let T : Ideal Γ :=
    { carrier := { x ∈ I | ∀ m : ℕ, ∃ y : Γ, (m ≠ 0 → y ∈ I) ∧ (m ! : Γ) * y = x ^ m }
      zero_mem' := ⟨I.zero_mem, fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · exact ⟨1, fun h ↦ (h rfl).elim, by simp⟩
        · exact ⟨0, fun _ ↦ I.zero_mem, by rw [mul_zero, zero_pow hm]⟩⟩
      add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
        refine ⟨I.add_mem hx₁.1 hx₂.1, fun m ↦ ?_⟩
        choose u₁ hu₁I hu₁ using hx₁.2; choose u₂ hu₂I hu₂ using hx₂.2
        refine ⟨∑ ab ∈ Finset.antidiagonal m, u₁ ab.1 * u₂ ab.2, fun hm ↦ I.sum_mem fun ab hab ↦ ?_,
          ?_⟩
        · have hsum := Finset.mem_antidiagonal.mp hab
          rcases eq_or_ne ab.1 0 with ha0 | ha0
          · exact I.mul_mem_left _ (hu₂I ab.2 (by omega))
          · exact I.mul_mem_right _ (hu₁I ab.1 ha0)
        · rw [Finset.mul_sum, Commute.add_pow' (Commute.all x₁ x₂)]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hfac : (m ! : Γ) = (m.choose ab.1 : Γ) * (ab.1 ! : Γ) * (ab.2 ! : Γ) := by
            rw [← Finset.mem_antidiagonal.mp hab]; norm_cast
            rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
          rw [nsmul_eq_mul, hfac, ← hu₁ ab.1, ← hu₂ ab.2]; ring
      smul_mem' := fun a x hx ↦ ⟨I.smul_mem a hx.1, fun m ↦ by
        obtain ⟨u, huI, hu⟩ := hx.2 m
        exact ⟨a ^ m * u, fun hm ↦ I.mul_mem_left _ (huI hm), by
          rw [smul_eq_mul, mul_pow, ← mul_assoc, mul_comm (m ! : Γ) (a ^ m), mul_assoc, hu]⟩⟩ }
  have hle : augmentationIdeal P F ≤ T := by
    rw [augmentationIdeal_eq_span, Ideal.span_le]; rintro _ ⟨n, v, hn, rfl⟩
    exact ⟨dp_mem_augmentationIdeal hn v, fun m ↦ ⟨Nat.uniformBell m n • dp P (m * n) v,
      fun hm ↦ Submodule.smul_of_tower_mem I _ (dp_mem_augmentationIdeal (mul_ne_zero hm hn) v),
      by rw [pow_dp_eq_factorial_mul_uniformBell hn v m, ← nsmul_eq_mul, mul_smul]⟩⟩
  exact (hle hz).2 k

private noncomputable def augmentationDividedPowersFree (R : Type*) {F : Type*}
    [AddCommGroup F] [Module (MvPolynomial R ℤ) F] [Module.Free (MvPolynomial R ℤ) F] :
    DividedPowers (augmentationIdeal (MvPolynomial R ℤ) F) :=
  dividedPowersOfNatTorsionFree (augmentationIdeal (MvPolynomial R ℤ) F)
    (nat_torsion_free_free_mvPolynomial R) (fun k {_} hz ↦ exists_factorial_div_free R k hz)

private lemma augmentationDividedPowersFree_dp (R : Type*) {F : Type*}
    [AddCommGroup F] [Module (MvPolynomial R ℤ) F] [Module.Free (MvPolynomial R ℤ) F]
    (k : ℕ) {n : ℕ} (hn : n ≠ 0) (v : F) :
    (augmentationDividedPowersFree R).dpow k (dp (MvPolynomial R ℤ) n v) =
      Nat.uniformBell k n • dp (MvPolynomial R ℤ) (k * n) v := by
  classical
  apply nat_torsion_free_free_mvPolynomial R (Nat.factorial_ne_zero k)
  have hz : dp (MvPolynomial R ℤ) n v ∈ augmentationIdeal (MvPolynomial R ℤ) F :=
    dp_mem_augmentationIdeal hn v
  rw [augmentationDividedPowersFree, dividedPowersOfNatTorsionFree]
  change (k ! : DividedPowerAlgebra (MvPolynomial R ℤ) F) *
    (if h : dp (MvPolynomial R ℤ) n v ∈ _ then Exists.choose (exists_factorial_div_free R k h)
      else 0) = _
  rw [dite_eq_left hz, (Exists.choose_spec (exists_factorial_div_free R k hz)).2,
    pow_dp_eq_factorial_mul_uniformBell hn v k, ← nsmul_eq_mul, mul_smul]

private lemma ker_map_surjective {P F R M : Type*} [CommRing P] [CommRing R] [Algebra P R]
    [AddCommGroup F] [Module P F] [AddCommGroup M] [Module P M] [Module R M]
    [IsScalarTower P R M] (hsurjR : Function.Surjective (algebraMap P R))
    {p : F →ₗ[P] M} (hp : Function.Surjective p) :
    RingHom.ker (map R p).toRingHom =
      (RingHom.ker (algebraMap P R)).map (algebraMap P (DividedPowerAlgebra P F)) ⊔
        Ideal.span { x | ∃ n : ℕ, n ≠ 0 ∧ ∃ u : F, p u = 0 ∧ dp P n u = x } := by
  let K₀ := (RingHom.ker (algebraMap P R)).map (algebraMap P (DividedPowerAlgebra P F))
  let K := K₀ ⊔ Ideal.span { x | ∃ n : ℕ, n ≠ 0 ∧ ∃ u : F, p u = 0 ∧ dp P n u = x }
  have hΦ_alg : ∀ a : P, (map R p).toRingHom (algebraMap P _ a) =
      algebraMap R _ (algebraMap P R a) := fun a ↦ by
    change map R p (algebraMap P _ a) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply P R (DividedPowerAlgebra R M)]
  refine le_antisymm ?_ (sup_le ?_ (Ideal.span_le.mpr ?_))
  · let q : DividedPowerAlgebra P F →+* DividedPowerAlgebra P F ⧸ K := Ideal.Quotient.mk K
    have hcongr : ∀ {u v : F}, p u = p v → ∀ n : ℕ, q (dp P n u) = q (dp P n v) :=
      fun {u v} huv n ↦ by
      have hw : p (u - v) = 0 := by rw [map_sub, huv, sub_self]
      rw [show u = v + (u - v) from (add_sub_cancel v u).symm, dp_add, map_sum,
        Finset.sum_eq_single (n, 0)]
      · dsimp only; rw [dp_zero, mul_one]
      · intro kl hkl hne
        have hkl2 : kl.2 ≠ 0 := by
          have hsum := Finset.mem_antidiagonal.mp hkl; intro h0; apply hne; ext <;> omega
        have hmem_span : dp P kl.2 (u - v) ∈
            Ideal.span { x | ∃ n : ℕ, n ≠ 0 ∧ ∃ w : F, p w = 0 ∧ dp P n w = x } :=
          Ideal.subset_span ⟨kl.2, hkl2, u - v, hw, rfl⟩
        rw [RingHom.map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (le_sup_right (a := K₀) hmem_span)]
        exact mul_zero (q (dp P kl.1 v))
      · exact fun h ↦ (h (by simp)).elim
    let α₀ : P ⧸ RingHom.ker (algebraMap P R) →+* DividedPowerAlgebra P F ⧸ K :=
      Ideal.Quotient.lift (RingHom.ker (algebraMap P R))
        (q.comp (algebraMap P (DividedPowerAlgebra P F))) fun _ ha ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr <| le_sup_left (a := K₀) (Ideal.mem_map_of_mem _ ha)
    let α : R →+* DividedPowerAlgebra P F ⧸ K :=
      α₀.comp (RingHom.quotientKerEquivOfSurjective hsurjR).symm.toRingHom
    have hα : ∀ a : P, α (algebraMap P R a) = q (algebraMap P _ a) := fun a ↦ by
      have heq : (RingHom.quotientKerEquivOfSurjective hsurjR).symm (algebraMap P R a) =
          Ideal.Quotient.mk (RingHom.ker (algebraMap P R)) a :=
        (RingHom.quotientKerEquivOfSurjective hsurjR).injective
          (by rw [RingEquiv.apply_symm_apply]; rfl)
      change α₀ ((RingHom.quotientKerEquivOfSurjective hsurjR).symm (algebraMap P R a)) = _
      rw [heq]; rfl
    let s : M → F := Function.surjInv hp
    have hs : ∀ m, p (s m) = m := Function.surjInv_eq hp
    let Ψ₀ : MvPolynomial (ℕ × M) R →+* DividedPowerAlgebra P F ⧸ K :=
      MvPolynomial.eval₂Hom α (fun nm ↦ q (dp P nm.1 (s nm.2)))
    have hΨ₀_rel : ∀ u v : MvPolynomial (ℕ × M) R, Rel R M u v → Ψ₀ u = Ψ₀ v := by
      intro u v hrel; cases hrel with
      | rfl_zero => rfl
      | @zero m => simp [Ψ₀, dp_zero]
      | @smul r n m =>
        obtain ⟨a, rfl⟩ := hsurjR r
        have hps : p (s ((algebraMap P R a) • m)) = p (a • s m) := by
          rw [hs, map_smul, hs, algebra_compatible_smul R a m]
        simp only [Ψ₀, MvPolynomial.eval₂Hom_X', hcongr hps n, dp_smul, Algebra.smul_def, map_mul,
          map_pow, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, hα]
      | @mul k l m =>
        simp only [Ψ₀, map_mul, MvPolynomial.eval₂Hom_X', map_nsmul]
        rw [← map_mul, dp_mul, map_nsmul]
      | @add n m₁ m₂ =>
        have hps : p (s (m₁ + m₂)) = p (s m₁ + s m₂) := by rw [hs, map_add, hs, hs]
        simp only [Ψ₀, MvPolynomial.eval₂Hom_X', hcongr hps n, dp_add, map_sum, map_mul]
    let Ψ : DividedPowerAlgebra R M →+* DividedPowerAlgebra P F ⧸ K :=
      (ringCon R M).lift Ψ₀ (RingCon.ringConGen_le.mpr hΨ₀_rel)
    have hcomp : ∀ z : DividedPowerAlgebra P F, Ψ ((map R p).toRingHom z) = q z := fun z ↦ by
      induction z using DividedPowerAlgebra.induction_on with
      | C a => rw [hΦ_alg]; change Ψ₀ (MvPolynomial.C (algebraMap P R a)) = _; simp [Ψ₀, hα]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | dp x n v hx =>
        rw [map_mul, map_mul, hx, RingHom.map_mul]; refine congrArg (q x * ·) ?_
        change Ψ (map R p (dp P n v)) = _; rw [map_apply_dp]
        change Ψ₀ (MvPolynomial.X (n, p v)) = q (dp P n v)
        rw [MvPolynomial.eval₂Hom_X']; exact hcongr (hs (p v)) n
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hcomp z, RingHom.mem_ker.mp hz, map_zero])
  · exact Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, hΦ_alg, RingHom.mem_ker.mp ha, map_zero]
  · rintro _ ⟨n, hn, u, hu, rfl⟩
    change map R p (dp P n u) = 0; rw [map_apply_dp, hu, dp_null_of_ne_zero hn]

private noncomputable def augmentationDividedPowersOfSurjective {P F R M : Type*} [CommRing P]
    [CommRing R] [Algebra P R] [AddCommGroup F] [Module P F] [AddCommGroup M] [Module P M]
    [Module R M] [IsScalarTower P R M] (hsurjR : Function.Surjective (algebraMap P R))
    {p : F →ₗ[P] M} (hp : Function.Surjective p) (hF : DividedPowers (augmentationIdeal P F))
    (hF_dp : ∀ (k : ℕ) {n : ℕ}, n ≠ 0 → ∀ (v : F),
      hF.dpow k (dp P n v) = Nat.uniformBell k n • dp P (k * n) v) :
    DividedPowers (augmentationIdeal R M) := by
  let Φ := (map R p).toRingHom
  have hΦ_alg : ∀ a : P, Φ (algebraMap P _ a) = algebraMap R _ (algebraMap P R a) := fun a ↦ by
    change map R p (algebraMap P _ a) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply P R (DividedPowerAlgebra R M)]
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    induction z using DividedPowerAlgebra.induction_on with
    | C r => obtain ⟨a, rfl⟩ := hsurjR r; exact ⟨algebraMap P _ a, hΦ_alg a⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩
    | dp x n m hx =>
      obtain ⟨x', rfl⟩ := hx; obtain ⟨v, rfl⟩ := hp m
      exact ⟨x' * dp P n v, by rw [map_mul]; exact congrArg (Φ x' * ·) (map_apply_dp R p)⟩
  have hmap : augmentationIdeal R M = (augmentationIdeal P F).map Φ := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun _ hz ↦ map_mem_augmentationIdeal p hz)
    rw [augmentationIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨n, m, hn, rfl⟩; obtain ⟨v, rfl⟩ := hp m; rw [← map_apply_dp R p]
    exact Ideal.mem_map_of_mem Φ (dp_mem_augmentationIdeal hn v)
  have hsub : hF.IsSubDPIdeal (RingHom.ker Φ ⊓ augmentationIdeal P F) := by
    let K₀ := (RingHom.ker (algebraMap P R)).map (algebraMap P (DividedPowerAlgebra P F))
    let S₁ : Set (DividedPowerAlgebra P F) :=
      { x | ∃ n : ℕ, n ≠ 0 ∧ ∃ u : F, p u = 0 ∧ dp P n u = x }
    have hS₁ : S₁ ⊆ augmentationIdeal P F := by
      rintro _ ⟨n, hn, u, -, rfl⟩; exact dp_mem_augmentationIdeal hn u
    have hJ₁_le : Ideal.span S₁ ≤ augmentationIdeal P F := Ideal.span_le.mpr hS₁
    have hinf : (K₀ ⊔ Ideal.span S₁) ⊓ augmentationIdeal P F =
        (K₀ ⊓ augmentationIdeal P F) ⊔ Ideal.span S₁ := by
      refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left) (le_inf le_sup_right hJ₁_le))
      rintro z ⟨hzK, hzI⟩; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hzK
      have huI : u ∈ augmentationIdeal P F := by
        simpa only [add_sub_cancel_right] using (augmentationIdeal P F).sub_mem hzI (hJ₁_le hv)
      exact Submodule.mem_sup.mpr ⟨u, ⟨hu, huI⟩, v, hv, rfl⟩
    rw [ker_map_surjective hsurjR hp, hinf]
    refine DividedPowers.isSubDPIdeal_sup ?_ ?_
    · rw [map_algebraMap_inf_augmentationIdeal_eq_mul,
        (Commute.all (augmentationIdeal P F) K₀).symm]
      exact (DividedPowers.SubDPIdeal.prod (hI := hF) K₀).toIsSubDPIdeal
    · rw [DividedPowers.span_isSubDPIdeal_iff hS₁]
      rintro k hk _ ⟨n, hn, u, hu, rfl⟩; rw [hF_dp k hn u]
      exact Submodule.smul_of_tower_mem _ _
        (Ideal.subset_span ⟨k * n, mul_ne_zero hk hn, u, hu, rfl⟩)
  exact DividedPowers.Quotient.OfSurjective.dividedPowers hF hΦ_surj hmap hsub

private lemma augmentationDividedPowersOfSurjective_dp {P F R M : Type*} [CommRing P]
    [CommRing R] [Algebra P R] [AddCommGroup F] [Module P F] [AddCommGroup M] [Module P M]
    [Module R M] [IsScalarTower P R M] (hsurjR : Function.Surjective (algebraMap P R))
    {p : F →ₗ[P] M} (hp : Function.Surjective p) (hF : DividedPowers (augmentationIdeal P F))
    (hF_dp : ∀ (k : ℕ) {n : ℕ}, n ≠ 0 → ∀ (v : F),
      hF.dpow k (dp P n v) = Nat.uniformBell k n • dp P (k * n) v)
    (k : ℕ) {n : ℕ} (hn : n ≠ 0) (m : M) :
    (augmentationDividedPowersOfSurjective hsurjR hp hF hF_dp).dpow k (dp R n m) =
      Nat.uniformBell k n • dp R (k * n) m := by
  obtain ⟨v, rfl⟩ := hp m
  have hmor : hF.IsDPMorphism (augmentationDividedPowersOfSurjective hsurjR hp hF hF_dp)
      (map R p).toRingHom := by
    rw [augmentationDividedPowersOfSurjective]
    exact DividedPowers.Quotient.OfSurjective.isDPMorphism hF _ _ _
  have h1 : dp R n (p v) = (map R p).toRingHom (dp P n v) := (map_apply_dp R p).symm
  rw [h1, hmor.dpow_comp (dp P n v) (dp_mem_augmentationIdeal hn v), hF_dp k hn v, map_nsmul]
  change Nat.uniformBell k n • map R p (dp P (k * n) v) = _; rw [map_apply_dp]

private noncomputable def mvPolyToRing (R : Type*) [CommRing R] : MvPolynomial R ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) id

private lemma mvPolyToRing_surjective (R : Type*) [CommRing R] :
    Function.Surjective (mvPolyToRing R) :=
  fun r ↦ ⟨MvPolynomial.X r, MvPolynomial.eval₂Hom_X' _ _ r⟩

/-- For every commutative ring `R` and `R`-module `M`, `augmentationDividedPowers R M` is the
canonical divided-power structure on `augmentationIdeal R M`, sending `dp R n m` (`n ≠ 0`) under
`dpow k` to `Nat.uniformBell k n • dp R (k * n) m`. -/
noncomputable def augmentationDividedPowers (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : DividedPowers (augmentationIdeal R M) := by
  let instAlgPR : Algebra (MvPolynomial R ℤ) R := (mvPolyToRing R).toAlgebra
  let instModPM : Module (MvPolynomial R ℤ) M := Module.compHom M (mvPolyToRing R)
  have instTower : @IsScalarTower (MvPolynomial R ℤ) R M instAlgPR.toSMul _ instModPM.toSMul :=
    ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  have instFreeF : Module.Free (MvPolynomial R ℤ) (M →₀ MvPolynomial R ℤ) :=
    Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.refl (MvPolynomial R ℤ) _))
  let p : (M →₀ MvPolynomial R ℤ) →ₗ[MvPolynomial R ℤ] M :=
    @Finsupp.linearCombination M M (MvPolynomial R ℤ) _ _ instModPM id
  have hp : Function.Surjective p := fun m ↦ ⟨Finsupp.single m 1,
    by simp [p, @Finsupp.linearCombination_single M M (MvPolynomial R ℤ) _ _ instModPM]⟩
  exact @augmentationDividedPowersOfSurjective (MvPolynomial R ℤ) (M →₀ MvPolynomial R ℤ) R M
    _ _ instAlgPR _ _ _ instModPM _ instTower (mvPolyToRing_surjective R) p hp
    (augmentationDividedPowersFree R) (augmentationDividedPowersFree_dp R)

/-- On positive generators `dp R n m` (`n ≠ 0`), the `k`-th canonical divided power is
`Nat.uniformBell k n • dp R (k * n) m`. -/
@[simp, grind =]
theorem augmentationDividedPowers_dp (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) {n : ℕ} (hn : n ≠ 0) (m : M) :
    (augmentationDividedPowers R M).dpow k (dp R n m) = Nat.uniformBell k n • dp R (k * n) m := by
  let instAlgPR : Algebra (MvPolynomial R ℤ) R := (mvPolyToRing R).toAlgebra
  let instModPM : Module (MvPolynomial R ℤ) M := Module.compHom M (mvPolyToRing R)
  have instTower : @IsScalarTower (MvPolynomial R ℤ) R M instAlgPR.toSMul _ instModPM.toSMul :=
    ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  have instFreeF : Module.Free (MvPolynomial R ℤ) (M →₀ MvPolynomial R ℤ) :=
    Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.refl (MvPolynomial R ℤ) _))
  let p : (M →₀ MvPolynomial R ℤ) →ₗ[MvPolynomial R ℤ] M :=
    @Finsupp.linearCombination M M (MvPolynomial R ℤ) _ _ instModPM id
  have hp : Function.Surjective p := fun m ↦ ⟨Finsupp.single m 1,
    by simp [p, @Finsupp.linearCombination_single M M (MvPolynomial R ℤ) _ _ instModPM]⟩
  rw [augmentationDividedPowers]
  exact @augmentationDividedPowersOfSurjective_dp (MvPolynomial R ℤ) (M →₀ MvPolynomial R ℤ) R M
    _ _ instAlgPR _ _ _ instModPM _ instTower (mvPolyToRing_surjective R) p hp
    (augmentationDividedPowersFree R) (augmentationDividedPowersFree_dp R) k n hn m

end AugmentationConstruction

section AugmentationAPI
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On degree-one generators `dp R 1 m`, the `k`-th canonical divided power is `dp R k m`. -/
theorem augmentationDividedPowers_dp_one (k : ℕ) (m : M) :
    (augmentationDividedPowers R M).dpow k (dp R 1 m) = dp R k m := by
  rw [augmentationDividedPowers_dp R M k one_ne_zero m, Nat.uniformBell_one_right, mul_one,
    one_smul]

/-- On embedded degree-one elements `embed R M m`, the `k`-th canonical divided power is
`dp R k m`. -/
@[simp, grind =]
theorem augmentationDividedPowers_embed (k : ℕ) (m : M) :
    (augmentationDividedPowers R M).dpow k (embed R M m) = dp R k m :=
  augmentationDividedPowers_dp_one k m

/-- Uniqueness of the canonical divided-power structure on `augmentationIdeal R M` from its values
on degree-one generators `dp R 1 m` (`k ≠ 0`). -/
theorem augmentationDividedPowers_unique (hDP : DividedPowers (augmentationIdeal R M))
    (hdp : ∀ {k : ℕ}, k ≠ 0 → ∀ (m : M), hDP.dpow k (dp R 1 m) = dp R k m) :
    hDP = augmentationDividedPowers R M := by
  refine (augmentationDividedPowers R M).dpow_eq_from_gens hDP augmentationIdeal_eq_span ?_
  rintro k _ ⟨n, m, hn, rfl⟩
  rw [augmentationDividedPowers_dp R M k hn m]
  conv_rhs => rw [← hdp hn m]
  rw [hDP.dpow_comp hn (dp_mem_augmentationIdeal one_ne_zero m), ← nsmul_eq_mul]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_mul, dp_zero, hDP.dpow_zero (dp_mem_augmentationIdeal one_ne_zero m)]
  · rw [hdp (mul_ne_zero hk hn) m]

/-- Functoriality: `DividedPowerAlgebra.map S f` is a divided-power morphism between canonical
augmentation divided-power structures. -/
theorem augmentationDividedPowers_isDPMorphism_map {S N : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) :
    (augmentationDividedPowers R M).IsDPMorphism (augmentationDividedPowers S N)
      (map S f).toRingHom := by
  refine DividedPowers.IsDPMorphism.on_span (augmentationDividedPowers R M)
    (augmentationDividedPowers S N) augmentationIdeal_eq_span ?_ ?_
  · rintro _ ⟨n, m, hn, rfl⟩; change map S f (dp R n m) ∈ augmentationIdeal S N
    rw [map_apply_dp]; exact dp_mem_augmentationIdeal hn (f m)
  · rintro k _ ⟨n, m, hn, rfl⟩
    change map S f ((augmentationDividedPowers R M).dpow k (dp R n m)) =
      (augmentationDividedPowers S N).dpow k (map S f (dp R n m))
    rw [augmentationDividedPowers_dp R M k hn m, map_nsmul, map_apply_dp, map_apply_dp,
      augmentationDividedPowers_dp S N k hn (f m)]

/-- Bundled divided-power morphism attached to `DividedPowerAlgebra.map S f`. -/
noncomputable def mapDPMorphism {S N : Type*} [CommRing S] [Algebra R S] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) :
    DividedPowers.DPMorphism (augmentationDividedPowers R M) (augmentationDividedPowers S N) :=
  DividedPowers.DPMorphism.mk' (augmentationDividedPowers_isDPMorphism_map f)

/-- Evaluating `mapDPMorphism f` on `z` agrees with `DividedPowerAlgebra.map S f z`. -/
@[simp, grind =]
theorem mapDPMorphism_apply {S N : Type*} [CommRing S] [Algebra R S] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) (z : DividedPowerAlgebra R M) :
    mapDPMorphism f z = map S f z := by rfl

/-- Strong universal property (existence): `DividedPowerAlgebra.lift hL g hg` is a divided-power
morphism `(Γ_R(M), Γ_R(M)₊, δ) → (C, L, hL)`. -/
theorem isDPMorphism_lift {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L) (g : M →ₗ[R] C) (hg : ∀ m, g m ∈ L) :
    (augmentationDividedPowers R M).IsDPMorphism hL (lift hL g hg).toRingHom := by
  refine DividedPowers.IsDPMorphism.on_span (augmentationDividedPowers R M) hL
    augmentationIdeal_eq_span ?_ ?_
  · rintro _ ⟨n, m, hn, rfl⟩; change lift hL g hg (dp R n m) ∈ L
    rw [lift_apply_dp]; exact hL.dpow_mem hn (hg m)
  · rintro k _ ⟨n, m, hn, rfl⟩
    change lift hL g hg ((augmentationDividedPowers R M).dpow k (dp R n m)) =
      hL.dpow k (lift hL g hg (dp R n m))
    rw [augmentationDividedPowers_dp R M k hn m, map_nsmul, lift_apply_dp, lift_apply_dp,
      hL.dpow_comp hn (hg m), nsmul_eq_mul]

/-- Any divided-power `R`-algebra morphism `f : Γ_R(M) →ₐ[R] C` maps `embed R M m` into `L`. -/
theorem embed_mem_of_isDPMorphism {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L) {f : DividedPowerAlgebra R M →ₐ[R] C}
    (hf : (augmentationDividedPowers R M).IsDPMorphism hL f.toRingHom) (m : M) :
    f (embed R M m) ∈ L :=
  hf.ideal_comp (Ideal.mem_map_of_mem f.toRingHom (dp_mem_augmentationIdeal one_ne_zero m))

/-- Strong universal property (uniqueness): every divided-power `R`-algebra morphism
`f : Γ_R(M) →ₐ[R] C` equals `lift hL` of its restriction `f ∘ embed R M` to degree `1`. -/
theorem eq_lift_of_isDPMorphism {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L) {f : DividedPowerAlgebra R M →ₐ[R] C}
    (hf : (augmentationDividedPowers R M).IsDPMorphism hL f.toRingHom) :
    f = lift hL (f.toLinearMap.comp (embed R M)) (embed_mem_of_isDPMorphism hL hf) :=
  lift_unique hL (embed_mem_of_isDPMorphism hL hf) fun n m ↦ by
    change f (dp R n m) = hL.dpow n (f (embed R M m))
    rw [← augmentationDividedPowers_embed n m]
    exact hf.map_dpow (dp_mem_augmentationIdeal one_ne_zero m)

variable (R M) in
/-- Canonical bijection between divided-power `R`-algebra morphisms
`(Γ_R(M), Γ_R(M)₊, δ) → (C, L, hL)` and `R`-linear maps `M →ₗ[R] L`, given by restricting to
degree `1` (`m ↦ f (dp R 1 m)`). -/
noncomputable def dpMorphismEquiv {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L) :
    { f : DividedPowerAlgebra R M →ₐ[R] C //
        (augmentationDividedPowers R M).IsDPMorphism hL (f : DividedPowerAlgebra R M →+* C) } ≃
      (M →ₗ[R] L) where
  toFun f := (f.1.toLinearMap.comp (embed R M)).codRestrict (L.restrictScalars R)
    (embed_mem_of_isDPMorphism hL f.2)
  invFun g := ⟨lift hL ((L.restrictScalars R).subtype.comp g) fun m ↦ (g m).2,
    isDPMorphism_lift hL ((L.restrictScalars R).subtype.comp g) fun m ↦ (g m).2⟩
  left_inv f := Subtype.ext (eq_lift_of_isDPMorphism hL f.2).symm
  right_inv g := LinearMap.ext fun m ↦ Subtype.ext (lift_embed_apply hL (fun m ↦ (g m).2) m)

/-- Coercing `dpMorphismEquiv R M hL f m` from `L` to `C` yields `f.1 (dp R 1 m)`. -/
@[simp]
theorem coe_dpMorphismEquiv_apply {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L)
    (f : { f : DividedPowerAlgebra R M →ₐ[R] C //
        (augmentationDividedPowers R M).IsDPMorphism hL (f : DividedPowerAlgebra R M →+* C) })
    (m : M) :
    ((dpMorphismEquiv R M hL f m : L) : C) = f.1 (dp R 1 m) := by rfl

/-- Evaluating `(dpMorphismEquiv R M hL).symm g` on `dp R n m` yields `hL.dpow n (g m : C)`. -/
@[simp, grind =]
theorem dpMorphismEquiv_symm_apply_dp {C : Type*} [CommSemiring C] [Algebra R C] {L : Ideal C}
    (hL : DividedPowers L) (g : M →ₗ[R] L) (n : ℕ) (m : M) :
    ((dpMorphismEquiv R M hL).symm g).1 (dp R n m) = hL.dpow n (g m : C) :=
  lift_apply_dp hL (fun m ↦ (g m).2) n m

end AugmentationAPI

end DividedPowerAlgebra
