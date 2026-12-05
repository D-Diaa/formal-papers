module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Finite Abelian Kottwitz Obstruction Characters and Fourier Stabilization

In the Langlands--Kottwitz method for counting $\mathbb{F}_{p^r}$-points on PEL-type Shimura
varieties (R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. **5** (1992), 373--444, Section 6; S. W. Shin, *Galois representations arising from some
compact Shimura varieties*, Ann. of Math. (2) **173** (2011), 1645--1741, Section 3.3), each
candidate Frobenius--isogeny triple $(\gamma_0; \gamma, \delta)$ carries a cohomological
obstruction invariant $\alpha(\gamma_0; \gamma, \delta)$ in the finite abelian group
$\mathfrak{K}(I_0 / \mathbb{Q})^D$, contributing to a genuine isogeny class if and only if
$\alpha(\gamma_0; \gamma, \delta) = 0$. Finite Fourier inversion over the dual group of characters
$\kappa$ of $\mathfrak{K}(I_0 / \mathbb{Q})^D$ expands the indicator $\mathbf{1}_{\alpha = 0}$ into
a sum of $\kappa$-twisted orbital expressions amenable to endoscopic transfer.

## Main definitions and results

* `KottwitzObstruction.sum_addChar_eq_zero_of_ne_one`, `KottwitzObstruction.sum_addChar_eq_ite`,
  `KottwitzObstruction.sum_addChar_mul_inv_eq_ite`, and
  `KottwitzObstruction.sum_linear_combination_mul_inv_eq`: first-principles character orthogonality.
* `KottwitzObstruction.natCard_addChar_le_card`,
  `KottwitzObstruction.exists_addChar_apply_ne_one_of_card_eq`, and
  `KottwitzObstruction.sum_all_addChar_eq_ite`: Pontryagin duality when `|AddChar A K| = |A|`.
* `KottwitzObstruction.OrthogonalCharFamily`, `KottwitzObstruction.fullAddCharFamily`,
  `KottwitzObstruction.complexDualCharFamily`, and
  `KottwitzObstruction.zmodPrimitiveRootCharFamily`: finite indexed character duality structures.
* `KottwitzObstruction.obstructionIndicator`, `KottwitzObstruction.unobstructedSum`,
  `KottwitzObstruction.kappaTwistedSum`, `KottwitzObstruction.endoscopicDefectSum`, and
  `KottwitzObstruction.kottwitz_fourier_stabilization`: Fourier stabilization identity.
* `KottwitzObstruction.unobstructedSum_eq_sum_of_subsingleton`,
  `KottwitzObstruction.unobstructedSum_eq_sum_of_inv_eq_zero`, and
  `KottwitzObstruction.OrthogonalCharFamily.prod`: vanishing criteria and product factorization.
* Ground producers (`trivialCharFamily`, `zmodOneRatCharFamily`, `zmodTwoCharFamily`,
  `zmodFourCharFamily`, `kleinFourCharFamily`) and sharpness counterexamples
  (`zmodTwo_pure_obstructed_defect`, `zmodFour_complex_phase_cancellation`,
  `zmodTwoToZModEight_sum_ne_zero`, `isEmpty_orthogonalCharFamily_zmodFour_rat`).
-/

@[expose] public section

namespace KottwitzObstruction

/-! ## Section 1: Character Orthogonality on Finite Abelian Groups from First Principles -/

section CharacterOrthogonality

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Summing the trivial character `1 : AddChar A R` over `A` gives `(Fintype.card A : R)`. -/
theorem sum_addChar_one (R : Type*) [CommRing R] :
    ∑ a : A, (1 : AddChar A R) a = (Fintype.card A : R) := by
  have hval : ∀ a : A, (1 : AddChar A R) a = 1 := fun a ↦ one_apply a
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- From-scratch character vanishing: for any finite abelian group `A` and nontrivial character
`ψ : AddChar A K` (`ψ ≠ 1`) over an integral domain `K`, `∑ a : A, ψ a = 0`. -/
theorem sum_addChar_eq_zero_of_ne_one {K : Type*} [CommRing K] [IsDomain K]
    {ψ : AddChar A K} (hψ : ψ ≠ 1) :
    ∑ a : A, ψ a = 0 := by
  have hex : ∃ a₀ : A, ψ a₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hψ
    ext a
    exact hall a
  rcases hex with ⟨a₀, ha₀⟩
  have hshift : ∑ a : A, ψ (a₀ + a) = ∑ a : A, ψ a :=
    Fintype.sum_equiv (Equiv.addLeft a₀) (fun a ↦ ψ (a₀ + a)) (fun a ↦ ψ a) (fun _ ↦ rfl)
  have hmul : ∑ a : A, ψ (a₀ + a) = ψ a₀ * ∑ a : A, ψ a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact AddChar.map_add_eq_mul ψ a₀ a
  have hsub : (ψ a₀ - 1) * ∑ a : A, ψ a = 0 := by
    rw [sub_mul, one_mul, ← hmul, hshift, sub_self]
  rcases mul_eq_zero.mp hsub with hzero | hsum
  · exact False.elim (ha₀ (sub_eq_zero.mp hzero))
  · exact hsum

/-- Character sum dichotomy over an integral domain `K`. -/
theorem sum_addChar_eq_ite {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq (AddChar A K)] (ψ : AddChar A K) :
    ∑ a : A, ψ a = if ψ = 1 then (Fintype.card A : K) else 0 := by
  split_ifs with hψ
  · rw [hψ]
    exact sum_addChar_one K
  · exact sum_addChar_eq_zero_of_ne_one hψ

/-- Schur orthogonality of additive characters over an integral domain `K`. -/
theorem sum_addChar_mul_inv_eq_ite {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq (AddChar A K)] (ψ χ : AddChar A K) :
    ∑ a : A, ψ a * χ (-a) = if ψ = χ then (Fintype.card A : K) else 0 := by
  have hprod : ∑ a : A, ψ a * χ (-a) = ∑ a : A, (ψ * χ⁻¹) a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_apply, AddChar.inv_apply]
  rw [hprod, sum_addChar_eq_ite]
  simp only [mul_inv_eq_one]

/-- Finite Fourier coefficient extraction on `AddChar A K`. -/
theorem sum_linear_combination_mul_inv_eq {K : Type*} [CommRing K] [IsDomain K]
    {S : Finset (AddChar A K)} (c : AddChar A K → K) {χ : AddChar A K} (hχ : χ ∈ S) :
    ∑ a : A, (∑ ψ ∈ S, c ψ * ψ a) * χ (-a) = c χ * (Fintype.card A : K) := by
  classical
  have hexpand : ∀ a : A,
      (∑ ψ ∈ S, c ψ * ψ a) * χ (-a) = ∑ ψ ∈ S, c ψ * (ψ a * χ (-a)) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hterm : ∀ ψ ∈ S,
      ∑ a : A, c ψ * (ψ a * χ (-a)) =
        if ψ = χ then c ψ * (Fintype.card A : K) else 0 := by
    intro ψ _
    rw [← Finset.mul_sum, sum_addChar_mul_inv_eq_ite]
    split_ifs with h
    · rfl
    · exact mul_zero (c ψ)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S χ]
  simp only [hχ, ↓reduceIte]

end CharacterOrthogonality

/-! ## Section 2: Pontryagin Cardinality Bounds and Dual Evaluation Orthogonality -/

section PontryaginDuality

/-- Multiplicative isomorphism `AddChar A M ≃* (Multiplicative A →* Mˣ)`. -/
def addCharMulEquivMonoidHomUnits (A M : Type*) [AddCommGroup A] [CommMonoid M] :
    AddChar A M ≃* (Multiplicative A →* Mˣ) where
  toFun ψ := ψ.toMonoidHom.toHomUnits
  invFun f := AddChar.toMonoidHomEquiv.symm ((Units.coeHom M).comp f)
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ Units.ext rfl
  map_mul' _ _ := DFunLike.ext _ _ fun _ ↦ Units.ext rfl

@[scoped simp]
theorem addCharMulEquivMonoidHomUnits_apply_coe {A M : Type*} [AddCommGroup A] [CommMonoid M]
    (ψ : AddChar A M) (a : A) :
    ((addCharMulEquivMonoidHomUnits A M ψ (Multiplicative.ofAdd a) : Mˣ) : M) = ψ a := rfl

/-- Evaluating `ψ : AddChar (ZMod n) K` at `(1 : ZMod n)` lands in `rootsOfUnity n K`. -/
noncomputable def zmodAddCharEvalOneRoot (n : ℕ) (K : Type*) [CommMonoid K]
    (ψ : AddChar (ZMod n) K) : rootsOfUnity n K :=
  ⟨(ψ.val_isUnit (1 : ZMod n)).unit, by
    rw [mem_rootsOfUnity, ← Units.val_inj, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    rw [AddChar.map_zero_eq_one, Units.val_one]⟩

/-- An additive character on `ZMod n` is uniquely determined by `ψ 1`. -/
theorem zmodAddCharEvalOneRoot_injective (n : ℕ) [NeZero n] (K : Type*) [CommMonoid K] :
    Function.Injective (zmodAddCharEvalOneRoot n K) := by
  intro ψ χ h
  have hone : ψ (1 : ZMod n) = χ (1 : ZMod n) := by
    have hval := congrArg (fun u : rootsOfUnity n K ↦ ((u : Kˣ) : K)) h
    simpa only [zmodAddCharEvalOneRoot, IsUnit.unit_spec] using hval
  ext a
  have ha : a = a.val • (1 : ZMod n) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [ha, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, hone]

/-- Over an integral domain `K`, `AddChar (ZMod n) K` is finite for every `n ≠ 0`. -/
theorem finite_addChar_zmod (n : ℕ) [NeZero n] (K : Type*) [CommRing K] [IsDomain K] :
    Finite (AddChar (ZMod n) K) :=
  Finite.of_injective (zmodAddCharEvalOneRoot n K) (zmodAddCharEvalOneRoot_injective n K)

/-- Over an integral domain `K`, `Nat.card (AddChar (ZMod n) K) ≤ n`. -/
theorem natCard_addChar_zmod_le (n : ℕ) [NeZero n] (K : Type*) [CommRing K] [IsDomain K] :
    Nat.card (AddChar (ZMod n) K) ≤ n :=
  le_trans
    (Nat.card_le_card_of_injective (zmodAddCharEvalOneRoot n K)
      (zmodAddCharEvalOneRoot_injective n K))
    (card_rootsOfUnity K n)

private lemma natCard_addChar_zmod_pos (n : ℕ) [NeZero n] (K : Type*)
    [CommRing K] [IsDomain K] :
    0 < Nat.card (AddChar (ZMod n) K) :=
  Nat.card_pos_iff.mpr ⟨⟨1⟩, finite_addChar_zmod n K⟩

/-- Over any integral domain `K`, `AddChar B K` is finite for every finite abelian group `B`. -/
theorem finite_addChar (B K : Type*) [AddCommGroup B] [Finite B] [CommRing K] [IsDomain K] :
    Finite (AddChar B K) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative B)
  let eHom : AddChar B K ≃* ((i : ι) → (Multiplicative (ZMod (n i)) →* Kˣ)) :=
    (addCharMulEquivMonoidHomUnits B K).trans
      (e.monoidHomCongrLeft.trans
        (@Pi.monoidHomMulEquiv ι hι _ (fun i ↦ Multiplicative (ZMod (n i))) _ Kˣ _))
  have hcard : Nat.card (AddChar B K) =
      ∏ i : ι, Nat.card (Multiplicative (ZMod (n i)) →* Kˣ) := by
    rw [Nat.card_congr eHom.toEquiv, @Nat.card_pi ι _ hι]
  have hpos : 0 < Nat.card (AddChar B K) := by
    rw [hcard]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hne : NeZero (n i) := NeZero.of_gt (hn i)
    rw [← Nat.card_congr (addCharMulEquivMonoidHomUnits (ZMod (n i)) K).toEquiv]
    exact natCard_addChar_zmod_pos (n i) K
  exact Nat.finite_of_card_ne_zero hpos.ne'

/-- Over any integral domain `K`, `Nat.card (AddChar B K) ≤ Fintype.card B`. -/
theorem natCard_addChar_le_card (B K : Type*) [AddCommGroup B] [Fintype B]
    [CommRing K] [IsDomain K] :
    Nat.card (AddChar B K) ≤ Fintype.card B := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative B)
  let eHom : AddChar B K ≃* ((i : ι) → (Multiplicative (ZMod (n i)) →* Kˣ)) :=
    (addCharMulEquivMonoidHomUnits B K).trans
      (e.monoidHomCongrLeft.trans
        (@Pi.monoidHomMulEquiv ι hι _ (fun i ↦ Multiplicative (ZMod (n i))) _ Kˣ _))
  have hdom : Nat.card (AddChar B K) =
      ∏ i : ι, Nat.card (Multiplicative (ZMod (n i)) →* Kˣ) := by
    rw [Nat.card_congr eHom.toEquiv, @Nat.card_pi ι _ hι]
  have htarget : Fintype.card B = ∏ i : ι, n i := by
    have hmulCard : Fintype.card B = Nat.card (Multiplicative B) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr Multiplicative.ofAdd
    rw [hmulCard, Nat.card_congr e.toEquiv, @Nat.card_pi ι _ hι]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hdom, htarget]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hne : NeZero (n i) := NeZero.of_gt (hn i)
  rw [← Nat.card_congr (addCharMulEquivMonoidHomUnits (ZMod (n i)) K).toEquiv]
  exact natCard_addChar_zmod_le (n i) K

/-- Point separation under maximal character count `Fintype.card (AddChar A K) = Fintype.card A`. -/
theorem exists_addChar_apply_ne_one_of_card_eq {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommRing K] [IsDomain K] [Fintype (AddChar A K)]
    (hcard : Fintype.card (AddChar A K) = Fintype.card A) {a : A} (ha : a ≠ 0) :
    ∃ ψ : AddChar A K, ψ a ≠ 1 := by
  by_contra hall
  push Not at hall
  let H : AddSubgroup A := AddSubgroup.zmultiples a
  let hfinQ : Fintype (A ⧸ H) := Fintype.ofFinite (A ⧸ H)
  let hfinH : Fintype H := Fintype.ofFinite H
  have hker : ∀ (ψ : AddChar A K), H ≤ ψ.toAddMonoidHom.ker := by
    intro ψ x hx
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply]
    let u : Multiplicative A →* Kˣ := addCharMulEquivMonoidHomUnits A K ψ
    have hu_a : u (Multiplicative.ofAdd a) = 1 := by
      ext
      exact hall ψ
    have hu_zpow : u (Multiplicative.ofAdd (m • a)) = 1 := by
      rw [ofAdd_zsmul, map_zpow, hu_a, one_zpow]
    have hm : ψ (m • a) = 1 := congrArg Units.val hu_zpow
    rw [hm, ofMul_one]
  let liftChar : AddChar A K → AddChar (A ⧸ H) K := fun ψ ↦
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift H ψ.toAddMonoidHom (hker ψ))
  have hlift_inj : Function.Injective liftChar := by
    intro ψ χ h
    have hhom := AddChar.toAddMonoidHomEquiv.symm.injective h
    ext x
    have hx := DFunLike.congr_fun hhom (QuotientAddGroup.mk' H x)
    exact Additive.ofMul.injective hx
  have hcard_le_quot : Fintype.card (AddChar A K) ≤ @Fintype.card (A ⧸ H) hfinQ := by
    have hfinQuotChar : Finite (AddChar (A ⧸ H) K) := finite_addChar (A ⧸ H) K
    have h1 : Nat.card (AddChar A K) ≤ Nat.card (AddChar (A ⧸ H) K) :=
      @Nat.card_le_card_of_injective _ _ hfinQuotChar liftChar hlift_inj
    rw [Nat.card_eq_fintype_card] at h1
    exact le_trans h1 (@natCard_addChar_le_card (A ⧸ H) K _ hfinQ _ _)
  have hprod : Fintype.card A = @Fintype.card (A ⧸ H) hfinQ * @Fintype.card H hfinH := by
    rw [← Nat.card_eq_fintype_card (α := A)]
    rw [← @Nat.card_eq_fintype_card (A ⧸ H) hfinQ, ← @Nat.card_eq_fintype_card H hfinH]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  have hqpos : 0 < @Fintype.card (A ⧸ H) hfinQ := @Fintype.card_pos (A ⧸ H) hfinQ _
  have hH_le_one : @Fintype.card H hfinH ≤ 1 := by
    have hineq : @Fintype.card (A ⧸ H) hfinQ * @Fintype.card H hfinH ≤
        @Fintype.card (A ⧸ H) hfinQ * 1 := by
      rw [mul_one, ← hprod, ← hcard]
      exact hcard_le_quot
    exact Nat.le_of_mul_le_mul_left hineq hqpos
  have hsub : Subsingleton H := @Fintype.card_le_one_iff_subsingleton H hfinH |>.mp hH_le_one
  have ha_mem : a ∈ H := AddSubgroup.mem_zmultiples a
  have hzero_eq : (⟨a, ha_mem⟩ : H) = ⟨0, H.zero_mem⟩ := Subsingleton.elim _ _
  exact ha (Subtype.ext_iff.mp hzero_eq)

/-- Evaluation at `a : A` as an additive character on `AddChar A R`. -/
def evalAddChar {A R : Type*} [AddCommGroup A] [CommRing R] (a : A) :
    AddChar (AddChar A R) R :=
  AddChar.doubleDualEmb a

@[scoped simp]
theorem evalAddChar_apply {A R : Type*} [AddCommGroup A] [CommRing R]
    (a : A) (ψ : AddChar A R) : evalAddChar a ψ = ψ a := rfl

/-- Dual evaluation orthogonality across `AddChar A K` when `|AddChar A K| = |A|`. -/
theorem sum_all_addChar_eq_ite {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [CommRing K] [IsDomain K] [Fintype (AddChar A K)]
    (hcard : Fintype.card (AddChar A K) = Fintype.card A) (a : A) :
    ∑ ψ : AddChar A K, ψ a = if a = 0 then (Fintype.card (AddChar A K) : K) else 0 := by
  split_ifs with ha
  · rw [ha]
    have hzero : ∀ ψ : AddChar A K, ψ 0 = 1 := fun ψ ↦ AddChar.map_zero_eq_one ψ
    simp_rw [hzero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_apply_ne_one_of_card_eq hcard ha
    have hev_ne : evalAddChar (R := K) a ≠ 1 := by
      intro heq
      apply hψ₀
      exact DFunLike.congr_fun heq ψ₀
    exact sum_addChar_eq_zero_of_ne_one hev_ne

end PontryaginDuality

/-! ## Section 3: Finite Abelian Kottwitz Obstruction Character Families -/

/-- Finite indexed family of `R`-valued additive characters on an abelian obstruction group `A`
with distinguished trivial index `trivIdx` and Fourier evaluation orthogonality across `ι`. -/
structure OrthogonalCharFamily (A : Type*) (R : Type*) [AddCommGroup A] [CommRing R] where
  /-- Finite index type parametrizing the characters of `A`. -/
  ι : Type*
  /-- Finiteness instance on `ι`. -/
  [fintypeIdx : Fintype ι]
  /-- Decidable equality on `ι`. -/
  [decidableEqIdx : DecidableEq ι]
  /-- Distinguished index corresponding to the trivial character `1`. -/
  trivIdx : ι
  /-- Character map assigning an additive character `A → R` to each `κ : ι`. -/
  charAt : ι → AddChar A R
  /-- The distinguished index `trivIdx` maps to `1`. -/
  charAt_trivIdx : charAt trivIdx = 1
  /-- Evaluation orthogonality summed over `κ : ι`. -/
  sum_charAt : ∀ [DecidableEq A] (a : A),
    ∑ κ : ι, charAt κ a = if a = 0 then (Fintype.card ι : R) else 0

attribute [instance] OrthogonalCharFamily.fintypeIdx OrthogonalCharFamily.decidableEqIdx

section OrthogonalCharFamilyAPI

variable {A : Type*} [AddCommGroup A] {R : Type*} [CommRing R]

@[scoped simp]
theorem charAt_trivIdx_apply (F : OrthogonalCharFamily A R) (a : A) :
    F.charAt F.trivIdx a = 1 := by
  rw [F.charAt_trivIdx, one_apply]

/-- Every `OrthogonalCharFamily` satisfies `0 < Fintype.card F.ι` and `Fintype.card F.ι ≠ 0`. -/
theorem card_idx_pos (F : OrthogonalCharFamily A R) : 0 < Fintype.card F.ι :=
  Fintype.card_pos_iff.mpr ⟨F.trivIdx⟩

/-- The index cardinality `Fintype.card F.ι` is non-zero. -/
theorem card_idx_ne_zero (F : OrthogonalCharFamily A R) : Fintype.card F.ι ≠ 0 :=
  (card_idx_pos F).ne'

@[scoped simp] theorem sum_charAt_zero (F : OrthogonalCharFamily A R) :
    ∑ κ : F.ι, F.charAt κ 0 = (Fintype.card F.ι : R) := by
  classical
  simpa only [↓reduceIte] using F.sum_charAt (0 : A)

/-- For `a ≠ 0`, `∑ κ : F.ι, F.charAt κ a = 0` without requiring `[DecidableEq A]`. -/
theorem sum_charAt_of_ne_zero (F : OrthogonalCharFamily A R) {a : A} (ha : a ≠ 0) :
    ∑ κ : F.ι, F.charAt κ a = 0 := by
  classical
  simpa only [ha, ↓reduceIte] using F.sum_charAt a

/-- Deleting `F.trivIdx` at `a = 0` gives `(Fintype.card F.ι : R) - 1`. -/
theorem sum_erase_trivIdx_zero (F : OrthogonalCharFamily A R) :
    ∑ κ ∈ Finset.univ.erase F.trivIdx, F.charAt κ 0 = (Fintype.card F.ι : R) - 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun κ ↦ F.charAt κ 0)
    (Finset.mem_univ F.trivIdx)
  rw [AddChar.map_zero_eq_one, sum_charAt_zero] at hsplit
  exact eq_sub_of_add_eq' hsplit

/-- Deleting `F.trivIdx` at `a ≠ 0` gives `-1`. -/
theorem sum_erase_trivIdx_of_ne_zero (F : OrthogonalCharFamily A R) {a : A} (ha : a ≠ 0) :
    ∑ κ ∈ Finset.univ.erase F.trivIdx, F.charAt κ a = -1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun κ ↦ F.charAt κ a)
    (Finset.mem_univ F.trivIdx)
  rw [charAt_trivIdx_apply, sum_charAt_of_ne_zero F ha] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

/-- Over a characteristic-zero ring `R`, characters in `F` separate `a ≠ 0` from `0`. -/
theorem exists_charAt_ne_one_of_ne_zero [CharZero R] (F : OrthogonalCharFamily A R)
    {a : A} (ha : a ≠ 0) :
    ∃ κ : F.ι, F.charAt κ a ≠ 1 := by
  by_contra hall
  push Not at hall
  have hsum : ∑ κ : F.ι, F.charAt κ a = (Fintype.card F.ι : R) := by
    simp_rw [hall]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [sum_charAt_of_ne_zero F ha] at hsum
  exact card_idx_ne_zero F (Nat.cast_eq_zero.mp hsum.symm)

/-- Pullback of an `OrthogonalCharFamily` along `e : A ≃+ B`. -/
def OrthogonalCharFamily.comapAddEquiv {B : Type*} [AddCommGroup B]
    (F : OrthogonalCharFamily B R) (e : A ≃+ B) : OrthogonalCharFamily A R where
  ι := F.ι
  trivIdx := F.trivIdx
  charAt κ := (F.charAt κ).compAddMonoidHom e.toAddMonoidHom
  charAt_trivIdx := by
    ext a
    simp only [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom]
    rw [charAt_trivIdx_apply, one_apply]
  sum_charAt a := by
    simp only [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom]
    split_ifs with ha
    · rw [ha, map_zero, sum_charAt_zero]
    · exact sum_charAt_of_ne_zero F (fun h ↦ ha (e.map_eq_zero_iff.mp h))

/-- Pushforward of an `OrthogonalCharFamily` along `f : R →+* S`. -/
def OrthogonalCharFamily.mapRingHom {S : Type*} [CommRing S]
    (F : OrthogonalCharFamily A R) (f : R →+* S) : OrthogonalCharFamily A S where
  ι := F.ι
  trivIdx := F.trivIdx
  charAt κ := f.toMonoidHom.compAddChar (F.charAt κ)
  charAt_trivIdx := by
    ext a
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_compAddChar, MonoidHom.coe_ofClass,
      Function.comp_apply]
    rw [charAt_trivIdx_apply, map_one, one_apply]
  sum_charAt a := by
    have hmap : ∑ κ : F.ι, (f.toMonoidHom.compAddChar (F.charAt κ)) a =
        f (∑ κ : F.ι, F.charAt κ a) := by
      rw [map_sum]
      rfl
    rw [hmap, F.sum_charAt a]
    split_ifs with ha
    · exact map_natCast f (Fintype.card F.ι)
    · exact map_zero f

end OrthogonalCharFamilyAPI

/-- Full `AddChar A K` family whenever `Fintype.card (AddChar A K) = Fintype.card A`. -/
noncomputable def fullAddCharFamily {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommRing K] [IsDomain K] [Fintype (AddChar A K)]
    (hcard : Fintype.card (AddChar A K) = Fintype.card A) :
    OrthogonalCharFamily A K where
  ι := AddChar A K
  trivIdx := 1
  charAt ψ := ψ
  charAt_trivIdx := rfl
  sum_charAt a := sum_all_addChar_eq_ite hcard a

/-- Canonical complex Pontryagin dual `OrthogonalCharFamily A ℂ` for any finite abelian `A`. -/
noncomputable def complexDualCharFamily (A : Type*) [AddCommGroup A] [Fintype A] :
    OrthogonalCharFamily A ℂ :=
  let hexp : NeZero (Monoid.exponent (Multiplicative A)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  let hexpC : NeZero ((Monoid.exponent (Multiplicative A) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr hexp.out⟩
  let henough : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
    @IsSepClosed.hasEnoughRootsOfUnity ℂ _ (Monoid.exponent (Multiplicative A)) hexpC _
  let hfin : Fintype (AddChar A ℂ) :=
    @Fintype.ofFinite (AddChar A ℂ) (finite_addChar A ℂ)
  have hcard : @Fintype.card (AddChar A ℂ) hfin = Fintype.card A := by
    rw [← @Nat.card_eq_fintype_card (AddChar A ℂ) hfin]
    rw [Nat.card_congr (addCharMulEquivMonoidHomUnits A ℂ).toEquiv]
    rw [@CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ _ _ _ henough]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
  @fullAddCharFamily A ℂ _ _ _ _ hfin hcard

/-- The complex dual character family on `A` has index cardinality `Fintype.card A`. -/
theorem card_complexDualCharFamily (A : Type*) [AddCommGroup A] [Fintype A] :
    Fintype.card (complexDualCharFamily A).ι = Fintype.card A := by
  let hexp : NeZero (Monoid.exponent (Multiplicative A)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  let hexpC : NeZero ((Monoid.exponent (Multiplicative A) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr hexp.out⟩
  let henough : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
    @IsSepClosed.hasEnoughRootsOfUnity ℂ _ (Monoid.exponent (Multiplicative A)) hexpC _
  change @Fintype.card (AddChar A ℂ) (complexDualCharFamily A).fintypeIdx = Fintype.card A
  rw [← @Nat.card_eq_fintype_card (AddChar A ℂ) (complexDualCharFamily A).fintypeIdx]
  rw [Nat.card_congr (addCharMulEquivMonoidHomUnits A ℂ).toEquiv]
  rw [@CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ _ _ _ henough]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]

/-- Explicit `OrthogonalCharFamily (ZMod n) R` constructed from a primitive `n`-th root of unity. -/
def zmodPrimitiveRootCharFamily (n : ℕ) [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ n) : OrthogonalCharFamily (ZMod n) R where
  ι := ZMod n
  trivIdx := 0
  charAt κ := (AddChar.zmodChar n hζ.pow_eq_one).mulShift κ
  charAt_trivIdx := AddChar.mulShift_zero _
  sum_charAt a := by
    have hprim : (AddChar.zmodChar n hζ.pow_eq_one).IsPrimitive :=
      AddChar.zmodChar_primitive_of_primitive_root n hζ
    have hsum := AddChar.sum_mulShift a hprim
    simp only [AddChar.mulShift_apply, ZMod.card, apply_ite Nat.cast, Nat.cast_zero] at hsum ⊢
    exact hsum

@[scoped simp]
theorem card_zmodPrimitiveRootCharFamily (n : ℕ) [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    Fintype.card (zmodPrimitiveRootCharFamily n hζ).ι = n := by
  change Fintype.card (ZMod n) = n
  exact ZMod.card n

/-! ## Section 4: Fourier Indicator Inversion and Kottwitz Point-Counting Stabilization -/

section FourierStabilization

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

/-- Over a characteristic-zero field `K`, `(Fintype.card F.ι : K) ≠ 0`. -/
theorem card_idx_cast_ne_zero [CharZero K] (F : OrthogonalCharFamily A K) :
    (Fintype.card F.ι : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_idx_ne_zero F)

/-- Fourier indicator `(Fintype.card F.ι : K)⁻¹ * ∑ κ, F.charAt κ a` isolating `a = 0`. -/
noncomputable def obstructionIndicator (F : OrthogonalCharFamily A K) (a : A) : K :=
  (Fintype.card F.ι : K)⁻¹ * ∑ κ : F.ι, F.charAt κ a

/-- Fourier indicator inversion at `0`: `obstructionIndicator F 0 = 1`. -/
@[scoped simp]
theorem obstructionIndicator_zero [CharZero K] (F : OrthogonalCharFamily A K) :
    obstructionIndicator F 0 = 1 := by
  rw [obstructionIndicator, sum_charAt_zero]
  exact inv_mul_cancel₀ (card_idx_cast_ne_zero F)

/-- Fourier indicator inversion away from `0`: `obstructionIndicator F a = 0` for `a ≠ 0`. -/
theorem obstructionIndicator_of_ne_zero (F : OrthogonalCharFamily A K) {a : A} (ha : a ≠ 0) :
    obstructionIndicator F a = 0 := by
  rw [obstructionIndicator, sum_charAt_of_ne_zero F ha, mul_zero]

/-- Kronecker-delta formula for `obstructionIndicator F a`. -/
theorem obstructionIndicator_eq_ite [CharZero K] [DecidableEq A]
    (F : OrthogonalCharFamily A K) (a : A) :
    obstructionIndicator F a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · rw [ha, obstructionIndicator_zero]
  · exact obstructionIndicator_of_ne_zero F ha

/-- Evenness of `obstructionIndicator` under negation. -/
@[scoped simp]
theorem obstructionIndicator_neg [CharZero K] (F : OrthogonalCharFamily A K) (a : A) :
    obstructionIndicator F (-a) = obstructionIndicator F a := by
  classical
  rw [obstructionIndicator_eq_ite, obstructionIndicator_eq_ite, neg_eq_zero]

/-- Idempotence of `obstructionIndicator`. -/
@[scoped simp]
theorem obstructionIndicator_mul_self [CharZero K] (F : OrthogonalCharFamily A K) (a : A) :
    obstructionIndicator F a * obstructionIndicator F a = obstructionIndicator F a := by
  classical
  rw [obstructionIndicator_eq_ite]
  split_ifs
  · exact mul_one 1
  · exact mul_zero 0

/-- Normalization `∑ a : A, obstructionIndicator F a = 1` on any finite abelian group `A`. -/
theorem sum_obstructionIndicator [CharZero K] [Fintype A] (F : OrthogonalCharFamily A K) :
    ∑ a : A, obstructionIndicator F a = 1 := by
  classical
  simp_rw [obstructionIndicator_eq_ite]
  rw [Finset.sum_ite_eq' Finset.univ (0 : A)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Unobstructed Kottwitz point-counting sum over triples `x ∈ S` with `inv x = 0`. -/
def unobstructedSum {τ : Type*} [DecidableEq A] (S : Finset τ) (inv : τ → A)
    (weight : τ → K) : K :=
  ∑ x ∈ S with inv x = 0, weight x

/-- Obstructed complement sum over triples `x ∈ S` with `inv x ≠ 0`. -/
def obstructedSum {τ : Type*} [DecidableEq A] (S : Finset τ) (inv : τ → A)
    (weight : τ → K) : K :=
  ∑ x ∈ S with inv x ≠ 0, weight x

/-- `κ`-twisted orbital point-counting sum `∑ x ∈ S, F.charAt κ (inv x) * weight x`. -/
def kappaTwistedSum {τ : Type*} (F : OrthogonalCharFamily A K) (κ : F.ι)
    (S : Finset τ) (inv : τ → A) (weight : τ → K) : K :=
  ∑ x ∈ S, F.charAt κ (inv x) * weight x

/-- Endoscopic defect sum collecting the normalized `κ ≠ F.trivIdx` contributions. -/
noncomputable def endoscopicDefectSum {τ : Type*} (F : OrthogonalCharFamily A K)
    (S : Finset τ) (inv : τ → A) (weight : τ → K) : K :=
  (Fintype.card F.ι : K)⁻¹ *
    ∑ κ ∈ Finset.univ.erase F.trivIdx, kappaTwistedSum F κ S inv weight

/-- Fibrewise point-counting weight over triples in `S` having fixed invariant `a`. -/
def invariantFiberSum {τ : Type*} [DecidableEq A] (S : Finset τ) (inv : τ → A)
    (weight : τ → K) (a : A) : K :=
  ∑ x ∈ S with inv x = a, weight x

@[scoped simp] theorem unobstructedSum_empty {τ : Type*} [DecidableEq A]
    (inv : τ → A) (weight : τ → K) : unobstructedSum (∅ : Finset τ) inv weight = 0 := by
  simp only [unobstructedSum, Finset.filter_empty, Finset.sum_empty]

@[scoped simp] theorem obstructedSum_empty {τ : Type*} [DecidableEq A]
    (inv : τ → A) (weight : τ → K) : obstructedSum (∅ : Finset τ) inv weight = 0 := by
  simp only [obstructedSum, Finset.filter_empty, Finset.sum_empty]

@[scoped simp] theorem kappaTwistedSum_empty {τ : Type*} (F : OrthogonalCharFamily A K) (κ : F.ι)
    (inv : τ → A) (weight : τ → K) : kappaTwistedSum F κ (∅ : Finset τ) inv weight = 0 := by
  simp only [kappaTwistedSum, Finset.sum_empty]

@[scoped simp] theorem endoscopicDefectSum_empty {τ : Type*} (F : OrthogonalCharFamily A K)
    (inv : τ → A) (weight : τ → K) : endoscopicDefectSum F (∅ : Finset τ) inv weight = 0 := by
  simp only [endoscopicDefectSum, kappaTwistedSum_empty, Finset.sum_const_zero, mul_zero]

@[scoped simp] theorem invariantFiberSum_zero {τ : Type*} [DecidableEq A] (S : Finset τ)
    (inv : τ → A) (weight : τ → K) :
    invariantFiberSum S inv weight 0 = unobstructedSum S inv weight := rfl

/-- At `F.trivIdx`, `kappaTwistedSum` equals the untwisted sum `∑ x ∈ S, weight x`. -/
@[scoped simp]
theorem kappaTwistedSum_trivIdx {τ : Type*} (F : OrthogonalCharFamily A K)
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    kappaTwistedSum F F.trivIdx S inv weight = ∑ x ∈ S, weight x := by
  unfold kappaTwistedSum
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [charAt_trivIdx_apply, one_mul]

/-- Partition of `∑ x ∈ S, weight x` into unobstructed and obstructed pieces. -/
theorem unobstructedSum_add_obstructedSum {τ : Type*} [DecidableEq A]
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight + obstructedSum S inv weight = ∑ x ∈ S, weight x :=
  Finset.sum_filter_add_sum_filter_not S (fun x ↦ inv x = 0) weight

/-- Additivity of `unobstructedSum` in the weight function. -/
theorem unobstructedSum_add {τ : Type*} [DecidableEq A] (S : Finset τ) (inv : τ → A)
    (w₁ w₂ : τ → K) :
    unobstructedSum S inv (fun x ↦ w₁ x + w₂ x) =
      unobstructedSum S inv w₁ + unobstructedSum S inv w₂ := Finset.sum_add_distrib

/-- Scalar homogeneity of `unobstructedSum`. -/
theorem unobstructedSum_smul {τ : Type*} [DecidableEq A] (S : Finset τ) (inv : τ → A)
    (c : K) (weight : τ → K) :
    unobstructedSum S inv (fun x ↦ c * weight x) = c * unobstructedSum S inv weight :=
  (Finset.mul_sum _ _ _).symm

/-- Additivity of `kappaTwistedSum` in the weight function. -/
theorem kappaTwistedSum_add {τ : Type*} (F : OrthogonalCharFamily A K) (κ : F.ι)
    (S : Finset τ) (inv : τ → A) (w₁ w₂ : τ → K) :
    kappaTwistedSum F κ S inv (fun x ↦ w₁ x + w₂ x) =
      kappaTwistedSum F κ S inv w₁ + kappaTwistedSum F κ S inv w₂ := by
  unfold kappaTwistedSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ mul_add (F.charAt κ (inv x)) (w₁ x) (w₂ x)

/-- Scalar homogeneity of `kappaTwistedSum`. -/
theorem kappaTwistedSum_smul {τ : Type*} (F : OrthogonalCharFamily A K) (κ : F.ι)
    (S : Finset τ) (inv : τ → A) (c : K) (weight : τ → K) :
    kappaTwistedSum F κ S inv (fun x ↦ c * weight x) =
      c * kappaTwistedSum F κ S inv weight := by
  unfold kappaTwistedSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Additivity of `endoscopicDefectSum` in the weight function. -/
theorem endoscopicDefectSum_add {τ : Type*} (F : OrthogonalCharFamily A K)
    (S : Finset τ) (inv : τ → A) (w₁ w₂ : τ → K) :
    endoscopicDefectSum F S inv (fun x ↦ w₁ x + w₂ x) =
      endoscopicDefectSum F S inv w₁ + endoscopicDefectSum F S inv w₂ := by
  unfold endoscopicDefectSum
  simp_rw [kappaTwistedSum_add]
  rw [Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `endoscopicDefectSum`. -/
theorem endoscopicDefectSum_smul {τ : Type*} (F : OrthogonalCharFamily A K)
    (S : Finset τ) (inv : τ → A) (c : K) (weight : τ → K) :
    endoscopicDefectSum F S inv (fun x ↦ c * weight x) =
      c * endoscopicDefectSum F S inv weight := by
  unfold endoscopicDefectSum
  simp_rw [kappaTwistedSum_smul, ← Finset.mul_sum]
  ring

/-- Disjoint-union additivity of `unobstructedSum`, `kappaTwistedSum`, and `endoscopicDefectSum`. -/
theorem unobstructedSum_union_disjoint {τ : Type*} [DecidableEq τ] [DecidableEq A]
    {S₁ S₂ : Finset τ} (hdisj : Disjoint S₁ S₂) (inv : τ → A) (weight : τ → K) :
    unobstructedSum (S₁ ∪ S₂) inv weight =
      unobstructedSum S₁ inv weight + unobstructedSum S₂ inv weight := by
  unfold unobstructedSum
  rw [Finset.filter_union]
  exact Finset.sum_union (Finset.disjoint_filter_filter hdisj)

/-- Disjoint-union additivity of `kappaTwistedSum`. -/
theorem kappaTwistedSum_union_disjoint {τ : Type*} [DecidableEq τ]
    (F : OrthogonalCharFamily A K) (κ : F.ι)
    {S₁ S₂ : Finset τ} (hdisj : Disjoint S₁ S₂) (inv : τ → A) (weight : τ → K) :
    kappaTwistedSum F κ (S₁ ∪ S₂) inv weight =
      kappaTwistedSum F κ S₁ inv weight + kappaTwistedSum F κ S₂ inv weight :=
  Finset.sum_union hdisj

/-- Disjoint-union additivity of `endoscopicDefectSum`. -/
theorem endoscopicDefectSum_union_disjoint {τ : Type*} [DecidableEq τ]
    (F : OrthogonalCharFamily A K)
    {S₁ S₂ : Finset τ} (hdisj : Disjoint S₁ S₂) (inv : τ → A) (weight : τ → K) :
    endoscopicDefectSum F (S₁ ∪ S₂) inv weight =
      endoscopicDefectSum F S₁ inv weight + endoscopicDefectSum F S₂ inv weight := by
  unfold endoscopicDefectSum
  simp_rw [kappaTwistedSum_union_disjoint F _ hdisj]
  rw [Finset.sum_add_distrib, mul_add]

/-- Discrete Fourier transform representation of `kappaTwistedSum` over `invariantFiberSum`. -/
theorem kappaTwistedSum_eq_sum_invariantFiberSum {τ : Type*} [Fintype A] [DecidableEq A]
    (F : OrthogonalCharFamily A K) (κ : F.ι) (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    kappaTwistedSum F κ S inv weight =
      ∑ a : A, F.charAt κ a * invariantFiberSum S inv weight a := by
  unfold kappaTwistedSum invariantFiberSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := inv) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Indicator filtering identity `unobstructedSum = ∑ x ∈ S, obstructionIndicator * weight`. -/
theorem unobstructedSum_eq_sum_indicator {τ : Type*} [CharZero K] [DecidableEq A]
    (F : OrthogonalCharFamily A K) (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight = ∑ x ∈ S, obstructionIndicator F (inv x) * weight x := by
  unfold unobstructedSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [obstructionIndicator_eq_ite]
  split_ifs
  · exact (one_mul (weight x)).symm
  · exact (zero_mul (weight x)).symm

/-- Unsplit Fourier inversion: `unobstructedSum` equals the average of `kappaTwistedSum`. -/
theorem unobstructedSum_eq_avg_kappaTwistedSum {τ : Type*} [CharZero K] [DecidableEq A]
    (F : OrthogonalCharFamily A K) (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight =
      (Fintype.card F.ι : K)⁻¹ * ∑ κ : F.ι, kappaTwistedSum F κ S inv weight := by
  rw [unobstructedSum_eq_sum_indicator F S inv weight]
  have hexpand : ∀ x ∈ S,
      obstructionIndicator F (inv x) * weight x =
        (Fintype.card F.ι : K)⁻¹ * ∑ κ : F.ι, F.charAt κ (inv x) * weight x := by
    intro x _
    rw [obstructionIndicator, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl hexpand, ← Finset.mul_sum, Finset.sum_comm]
  rfl

/-- **Kottwitz Fourier Stabilization Identity** (Kottwitz 1992, Section 6; Shin 2011, Section 3.3):
the unobstructed point-counting sum equals the principal `κ = trivIdx` average plus the endoscopic
defect sum over `κ ≠ trivIdx`. -/
theorem kottwitz_fourier_stabilization {τ : Type*} [CharZero K] [DecidableEq A]
    (F : OrthogonalCharFamily A K) (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight =
      (Fintype.card F.ι : K)⁻¹ * (∑ x ∈ S, weight x) +
        endoscopicDefectSum F S inv weight := by
  rw [unobstructedSum_eq_avg_kappaTwistedSum F S inv weight]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun κ ↦ kappaTwistedSum F κ S inv weight) (Finset.mem_univ F.trivIdx)
  rw [← hsplit, kappaTwistedSum_trivIdx, mul_add]
  rfl

/-- Expression of `endoscopicDefectSum` in terms of `unobstructedSum` and `obstructedSum`. -/
theorem endoscopicDefectSum_eq_unobstructed_sub_obstructed {τ : Type*} [CharZero K]
    [DecidableEq A] (F : OrthogonalCharFamily A K) (S : Finset τ)
    (inv : τ → A) (weight : τ → K) :
    endoscopicDefectSum F S inv weight =
      (1 - (Fintype.card F.ι : K)⁻¹) * unobstructedSum S inv weight -
        (Fintype.card F.ι : K)⁻¹ * obstructedSum S inv weight := by
  have hstab := kottwitz_fourier_stabilization F S inv weight
  have hpart := unobstructedSum_add_obstructedSum S inv weight
  rw [← hpart] at hstab
  linear_combination -hstab

end FourierStabilization

/-! ## Section 5: Kottwitz--Harris--Taylor Vanishing Criteria and Direct-Product Compatibility -/

section VanishingAndProduct

/-- **Kottwitz--Harris--Taylor Vanishing Criterion 1 (Group Triviality)**: if `[Subsingleton F.ι]`
over a characteristic-zero field `K`, then `A` itself is a subsingleton. -/
theorem subsingleton_of_subsingleton_idx {A K : Type*} [AddCommGroup A] [Field K] [CharZero K]
    (F : OrthogonalCharFamily A K) [Subsingleton F.ι] :
    Subsingleton A := by
  refine Subsingleton.intro fun a b ↦ ?_
  by_contra hab
  obtain ⟨κ, hκ⟩ := exists_charAt_ne_one_of_ne_zero F (sub_ne_zero.mpr hab)
  rw [Subsingleton.elim κ F.trivIdx, charAt_trivIdx_apply] at hκ
  exact hκ rfl

/-- **Kottwitz--Harris--Taylor Vanishing Criterion 1a**: `[Subsingleton F.ι]` forces
`endoscopicDefectSum = 0`. -/
@[scoped simp]
theorem endoscopicDefectSum_eq_zero_of_subsingleton {A K τ : Type*} [AddCommGroup A]
    [Field K] (F : OrthogonalCharFamily A K) [Subsingleton F.ι]
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    endoscopicDefectSum F S inv weight = 0 := by
  unfold endoscopicDefectSum
  have hempty : (Finset.univ.erase F.trivIdx : Finset F.ι) = ∅ := by
    ext κ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
      iff_false, not_not]
    exact Subsingleton.elim κ F.trivIdx
  rw [hempty, Finset.sum_empty, mul_zero]

/-- **Kottwitz--Harris--Taylor Vanishing Criterion 1b**: when `[Subsingleton F.ι]`
($\mathfrak{K}(I_0 / \mathbb{Q}) = \{0\}$), `unobstructedSum S inv weight = ∑ x ∈ S, weight x`
unconditionally. -/
theorem unobstructedSum_eq_sum_of_subsingleton {A K τ : Type*} [AddCommGroup A] [DecidableEq A]
    [Field K] [CharZero K] (F : OrthogonalCharFamily A K) [Subsingleton F.ι]
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight = ∑ x ∈ S, weight x := by
  have hcard : Fintype.card F.ι = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨F.trivIdx, fun κ ↦ Subsingleton.elim κ F.trivIdx⟩
  rw [kottwitz_fourier_stabilization F S inv weight]
  rw [endoscopicDefectSum_eq_zero_of_subsingleton F S inv weight, add_zero]
  rw [hcard, Nat.cast_one, inv_one, one_mul]

/-- Cardinality-one form of endoscopic defect vanishing (`Fintype.card F.ι = 1`). -/
theorem endoscopicDefectSum_eq_zero_of_card_eq_one {A K τ : Type*} [AddCommGroup A]
    [Field K] (F : OrthogonalCharFamily A K) (hcard : Fintype.card F.ι = 1)
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    endoscopicDefectSum F S inv weight = 0 := by
  have hsub : Subsingleton F.ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact endoscopicDefectSum_eq_zero_of_subsingleton F S inv weight

/-- Cardinality-one form of Kottwitz--Harris--Taylor stabilization (`Fintype.card F.ι = 1`). -/
theorem unobstructedSum_eq_sum_of_card_eq_one {A K τ : Type*} [AddCommGroup A] [DecidableEq A]
    [Field K] [CharZero K] (F : OrthogonalCharFamily A K) (hcard : Fintype.card F.ι = 1)
    (S : Finset τ) (inv : τ → A) (weight : τ → K) :
    unobstructedSum S inv weight = ∑ x ∈ S, weight x := by
  have hsub : Subsingleton F.ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact unobstructedSum_eq_sum_of_subsingleton F S inv weight

/-- **Kottwitz--Harris--Taylor Vanishing Criterion 2a**: if `∀ x ∈ S, inv x = 0`, every
`kappaTwistedSum` equals `∑ x ∈ S, weight x`. -/
theorem kappaTwistedSum_eq_sum_of_inv_eq_zero {A K τ : Type*} [AddCommGroup A] [Field K]
    (F : OrthogonalCharFamily A K) (κ : F.ι) {S : Finset τ} {inv : τ → A}
    (weight : τ → K) (hinv : ∀ x ∈ S, inv x = 0) :
    kappaTwistedSum F κ S inv weight = ∑ x ∈ S, weight x := by
  unfold kappaTwistedSum
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hinv x hx, AddChar.map_zero_eq_one, one_mul]

/-- **Kottwitz--Harris--Taylor Vanishing Criterion 2b**: if `∀ x ∈ S, inv x = 0`, then
`unobstructedSum S inv weight = ∑ x ∈ S, weight x`. -/
theorem unobstructedSum_eq_sum_of_inv_eq_zero {A K τ : Type*} [AddCommGroup A] [DecidableEq A]
    [Field K] {S : Finset τ} {inv : τ → A} (weight : τ → K)
    (hinv : ∀ x ∈ S, inv x = 0) :
    unobstructedSum S inv weight = ∑ x ∈ S, weight x := by
  unfold unobstructedSum
  rw [Finset.filter_eq_self.mpr hinv]

/-- When `∀ x ∈ S, inv x = 0`, `endoscopicDefectSum` equals `(1 - |ι|⁻¹) * ∑ x ∈ S, weight x`. -/
theorem endoscopicDefectSum_of_inv_eq_zero {A K τ : Type*} [AddCommGroup A]
    [Field K] [CharZero K] (F : OrthogonalCharFamily A K)
    {S : Finset τ} {inv : τ → A} (weight : τ → K) (hinv : ∀ x ∈ S, inv x = 0) :
    endoscopicDefectSum F S inv weight =
      (1 - (Fintype.card F.ι : K)⁻¹) * ∑ x ∈ S, weight x := by
  classical
  have hob : obstructedSum S inv weight = 0 := by
    unfold obstructedSum
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmem := Finset.mem_filter.mp hx
    exact False.elim (hmem.2 (hinv x hmem.1))
  rw [endoscopicDefectSum_eq_unobstructed_sub_obstructed F S inv weight]
  rw [unobstructedSum_eq_sum_of_inv_eq_zero weight hinv, hob, mul_zero, sub_zero]

/-- **Equidistributed Fibre Vanishing Criterion**: constant `invariantFiberSum` across finite `A`
with injective `F.charAt` forces `endoscopicDefectSum = 0`. -/
theorem endoscopicDefectSum_eq_zero_of_fiber_const {A K τ : Type*} [AddCommGroup A]
    [Finite A] [DecidableEq A] [Field K]
    (F : OrthogonalCharFamily A K) (hinj : Function.Injective F.charAt)
    {S : Finset τ} {inv : τ → A} {weight : τ → K} {c : K}
    (hconst : ∀ a : A, invariantFiberSum S inv weight a = c) :
    endoscopicDefectSum F S inv weight = 0 := by
  let hfinA : Fintype A := Fintype.ofFinite A
  unfold endoscopicDefectSum
  have hzero : ∀ κ ∈ Finset.univ.erase F.trivIdx, kappaTwistedSum F κ S inv weight = 0 := by
    intro κ hκ
    have hne_idx : κ ≠ F.trivIdx := (Finset.mem_erase.mp hκ).1
    have hne_char : F.charAt κ ≠ 1 := by
      intro h1
      apply hne_idx
      apply hinj
      rw [h1, F.charAt_trivIdx]
    rw [@kappaTwistedSum_eq_sum_invariantFiberSum A _ K _ τ hfinA _ F κ S inv weight]
    simp_rw [hconst, ← Finset.sum_mul]
    rw [@sum_addChar_eq_zero_of_ne_one A _ hfinA K _ _ _ hne_char, zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Tensor-product additive character `(a₁, a₂) ↦ ψ₁ a₁ * ψ₂ a₂` on `A₁ × A₂`. -/
def tensorAddChar {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [CommRing R]
    (ψ₁ : AddChar A₁ R) (ψ₂ : AddChar A₂ R) : AddChar (A₁ × A₂) R where
  toFun p := ψ₁ p.1 * ψ₂ p.2
  map_zero_eq_one' := by
    simp only [Prod.fst_zero, Prod.snd_zero, AddChar.map_zero_eq_one, mul_one]
  map_add_eq_mul' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

@[scoped simp]
theorem tensorAddChar_apply {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [CommRing R]
    (ψ₁ : AddChar A₁ R) (ψ₂ : AddChar A₂ R) (p : A₁ × A₂) :
    tensorAddChar ψ₁ ψ₂ p = ψ₁ p.1 * ψ₂ p.2 := rfl

@[scoped simp]
theorem tensorAddChar_one_one {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [CommRing R] :
    tensorAddChar (1 : AddChar A₁ R) (1 : AddChar A₂ R) = 1 := by
  ext p
  simp only [tensorAddChar_apply, one_apply, mul_one]

/-- Direct product `F₁.prod F₂` on `A₁ × A₂` indexed by `F₁.ι × F₂.ι`. -/
def OrthogonalCharFamily.prod {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [CommRing R]
    (F₁ : OrthogonalCharFamily A₁ R) (F₂ : OrthogonalCharFamily A₂ R) :
    OrthogonalCharFamily (A₁ × A₂) R where
  ι := F₁.ι × F₂.ι
  trivIdx := (F₁.trivIdx, F₂.trivIdx)
  charAt p := tensorAddChar (F₁.charAt p.1) (F₂.charAt p.2)
  charAt_trivIdx := by
    rw [F₁.charAt_trivIdx, F₂.charAt_trivIdx, tensorAddChar_one_one]
  sum_charAt a := by
    rw [Fintype.sum_prod_type]
    simp_rw [tensorAddChar_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases ha₁ : a.1 = 0
    · by_cases ha₂ : a.2 = 0
      · have ha : a = 0 := Prod.ext ha₁ ha₂
        rw [ha₁, ha₂]
        simp only [ha, ↓reduceIte, sum_charAt_zero, Fintype.card_prod, Nat.cast_mul]
      · have ha : a ≠ 0 := fun h ↦ ha₂ (congrArg Prod.snd h)
        simp only [ha, ↓reduceIte, sum_charAt_of_ne_zero F₂ ha₂, mul_zero]
    · have ha : a ≠ 0 := fun h ↦ ha₁ (congrArg Prod.fst h)
      simp only [ha, ↓reduceIte, sum_charAt_of_ne_zero F₁ ha₁, zero_mul]

@[scoped simp] theorem card_prod_idx {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [CommRing R] (F₁ : OrthogonalCharFamily A₁ R) (F₂ : OrthogonalCharFamily A₂ R) :
    Fintype.card (F₁.prod F₂).ι = Fintype.card F₁.ι * Fintype.card F₂.ι :=
  Fintype.card_prod F₁.ι F₂.ι

@[scoped simp] theorem prod_trivIdx {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [CommRing R] (F₁ : OrthogonalCharFamily A₁ R) (F₂ : OrthogonalCharFamily A₂ R) :
    (F₁.prod F₂).trivIdx = (F₁.trivIdx, F₂.trivIdx) := rfl

@[scoped simp] theorem prod_charAt_apply {A₁ A₂ R : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [CommRing R] (F₁ : OrthogonalCharFamily A₁ R) (F₂ : OrthogonalCharFamily A₂ R)
    (κ : F₁.ι × F₂.ι) (a : A₁ × A₂) :
    (F₁.prod F₂).charAt κ a = F₁.charAt κ.1 a.1 * F₂.charAt κ.2 a.2 := rfl

/-- Multiplicative factorization of `obstructionIndicator` over `A₁ × A₂`. -/
theorem obstructionIndicator_prod {A₁ A₂ K : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [Field K] [CharZero K]
    (F₁ : OrthogonalCharFamily A₁ K) (F₂ : OrthogonalCharFamily A₂ K) (a : A₁ × A₂) :
    obstructionIndicator (F₁.prod F₂) a =
      obstructionIndicator F₁ a.1 * obstructionIndicator F₂ a.2 := by
  by_cases ha₁ : a.1 = 0
  · by_cases ha₂ : a.2 = 0
    · have ha : a = 0 := Prod.ext ha₁ ha₂
      rw [ha₁, ha₂, ha, obstructionIndicator_zero, obstructionIndicator_zero,
        obstructionIndicator_zero, mul_one]
    · have ha : a ≠ 0 := fun h ↦ ha₂ (congrArg Prod.snd h)
      rw [obstructionIndicator_of_ne_zero (F₁.prod F₂) ha,
        obstructionIndicator_of_ne_zero F₂ ha₂, mul_zero]
  · have ha : a ≠ 0 := fun h ↦ ha₁ (congrArg Prod.fst h)
    rw [obstructionIndicator_of_ne_zero (F₁.prod F₂) ha,
      obstructionIndicator_of_ne_zero F₁ ha₁, zero_mul]

/-- Multiplicative factorization of `kappaTwistedSum` on `S₁ ×ˢ S₂`. -/
theorem kappaTwistedSum_prod {A₁ A₂ K τ₁ τ₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [Field K] (F₁ : OrthogonalCharFamily A₁ K) (F₂ : OrthogonalCharFamily A₂ K)
    (κ : F₁.ι × F₂.ι) (S₁ : Finset τ₁) (S₂ : Finset τ₂)
    (inv₁ : τ₁ → A₁) (inv₂ : τ₂ → A₂) (weight₁ : τ₁ → K) (weight₂ : τ₂ → K) :
    kappaTwistedSum (F₁.prod F₂) κ (S₁ ×ˢ S₂) (fun p ↦ (inv₁ p.1, inv₂ p.2))
        (fun p ↦ weight₁ p.1 * weight₂ p.2) =
      kappaTwistedSum F₁ κ.1 S₁ inv₁ weight₁ *
        kappaTwistedSum F₂ κ.2 S₂ inv₂ weight₂ := by
  unfold kappaTwistedSum
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  change (F₁.prod F₂).charAt κ (inv₁ x₁, inv₂ x₂) * (weight₁ x₁ * weight₂ x₂) = _
  rw [prod_charAt_apply]
  ring

/-- Multiplicative factorization of `unobstructedSum` on `S₁ ×ˢ S₂`. -/
theorem unobstructedSum_prod {A₁ A₂ K τ₁ τ₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [DecidableEq A₁] [DecidableEq A₂] [Field K]
    (S₁ : Finset τ₁) (S₂ : Finset τ₂) (inv₁ : τ₁ → A₁) (inv₂ : τ₂ → A₂)
    (weight₁ : τ₁ → K) (weight₂ : τ₂ → K) :
    unobstructedSum (S₁ ×ˢ S₂) (fun p ↦ (inv₁ p.1, inv₂ p.2))
        (fun p ↦ weight₁ p.1 * weight₂ p.2) =
      unobstructedSum S₁ inv₁ weight₁ * unobstructedSum S₂ inv₂ weight₂ := by
  unfold unobstructedSum
  have hfilt :
      (S₁ ×ˢ S₂).filter (fun p : τ₁ × τ₂ ↦ (inv₁ p.1, inv₂ p.2) = (0 : A₁ × A₂)) =
        S₁.filter (fun x₁ ↦ inv₁ x₁ = 0) ×ˢ S₂.filter (fun x₂ ↦ inv₂ x₂ = 0) := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    tauto
  rw [hfilt, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]

end VanishingAndProduct

/-! ## Section 6: Concrete Ground Producers and Sharpness Counterexamples -/

section GroundProducersAndSharpness

/-! ### Producer 1: Trivial Obstruction Families on `Unit` and `ZMod 1` (`card = 1`) -/

/-- Polymorphic trivial `OrthogonalCharFamily` on `Unit` over `R`. -/
def unitCharFamily (R : Type*) [CommRing R] : OrthogonalCharFamily Unit R where
  ι := Unit
  trivIdx := ()
  charAt _ := 1
  charAt_trivIdx := rfl
  sum_charAt a := by
    rw [Subsingleton.elim a ()]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, one_apply, Finset.sum_singleton,
      ↓reduceIte, Fintype.card_unit, Nat.cast_one]

/-- Producer 1a: Concrete rational trivial character family on `Unit` (`card = 1`). -/
def trivialCharFamily : OrthogonalCharFamily Unit ℚ := unitCharFamily ℚ

@[scoped simp] theorem card_trivialCharFamily : Fintype.card trivialCharFamily.ι = 1 :=
  Fintype.card_unit

/-- Polymorphic trivial `OrthogonalCharFamily` on `ZMod 1` over `R`. -/
def zmodOneCharFamily (R : Type*) [CommRing R] : OrthogonalCharFamily (ZMod 1) R where
  ι := ZMod 1
  trivIdx := 0
  charAt _ := 1
  charAt_trivIdx := rfl
  sum_charAt a := by
    rw [Subsingleton.elim a 0]
    simp only [↓reduceIte, ZMod.card 1, Nat.cast_one]
    have huniv : (Finset.univ : Finset (ZMod 1)) = {0} :=
      Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0),
        fun _ ↦ Finset.mem_univ x⟩
    rw [huniv, Finset.sum_singleton, one_apply]

/-- Producer 1b: Concrete rational trivial character family on `ZMod 1` (`card = 1`). -/
def zmodOneRatCharFamily : OrthogonalCharFamily (ZMod 1) ℚ := zmodOneCharFamily ℚ

@[scoped simp] theorem card_zmodOneRatCharFamily : Fintype.card zmodOneRatCharFamily.ι = 1 :=
  ZMod.card 1

/-! ### Producer 2: Quadratic Sign Character Family on `ZMod 2` over `ℚ` (`card = 2`) -/

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmodTwo_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma finTwo_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Genuine quadratic sign additive character `ZMod 2 → ℚ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def zmodTwoSignChar : AddChar (ZMod 2) ℚ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by
    rcases zmodTwo_eq_zero_or_one a with rfl | rfl
    · rcases zmodTwo_eq_zero_or_one b with rfl | rfl
      · norm_num
      · simp only [zero_add, zmodTwo_one_ne_zero, ↓reduceIte, one_mul]
    · rcases zmodTwo_eq_zero_or_one b with rfl | rfl
      · simp only [add_zero, zmodTwo_one_ne_zero, ↓reduceIte, mul_one]
      · simp only [show (1 : ZMod 2) + 1 = 0 from rfl, zmodTwo_one_ne_zero, ↓reduceIte]
        norm_num

@[scoped simp] theorem zmodTwoSignChar_zero : zmodTwoSignChar (0 : ZMod 2) = 1 := rfl

@[scoped simp] theorem zmodTwoSignChar_one : zmodTwoSignChar (1 : ZMod 2) = -1 := rfl

/-- `zmodTwoSignChar` is nontrivial (`zmodTwoSignChar ≠ 1`). -/
theorem zmodTwoSignChar_ne_one : zmodTwoSignChar ≠ 1 := by
  intro h
  have h1 : zmodTwoSignChar 1 = (1 : AddChar (ZMod 2) ℚ) 1 := DFunLike.congr_fun h 1
  rw [zmodTwoSignChar_one, one_apply] at h1
  norm_num at h1

/-- Producer 2: Concrete `OrthogonalCharFamily (ZMod 2) ℚ` indexed by `Fin 2`. -/
def zmodTwoCharFamily : OrthogonalCharFamily (ZMod 2) ℚ where
  ι := Fin 2
  trivIdx := 0
  charAt i := if i = 0 then 1 else zmodTwoSignChar
  charAt_trivIdx := rfl
  sum_charAt a := by
    rw [Fin.sum_univ_two]
    have h10_fin : (1 : Fin 2) ≠ 0 := by decide
    rcases zmodTwo_eq_zero_or_one a with rfl | rfl
    · simp only [↓reduceIte, h10_fin, one_apply, zmodTwoSignChar_zero, Fintype.card_fin]
      norm_num
    · simp only [↓reduceIte, h10_fin, one_apply, zmodTwoSignChar_one, zmodTwo_one_ne_zero]
      norm_num

@[scoped simp]
theorem card_zmodTwoCharFamily : Fintype.card zmodTwoCharFamily.ι = 2 := Fintype.card_fin 2

@[scoped simp]
theorem zmodTwoCharFamily_charAt_one :
    zmodTwoCharFamily.charAt (1 : Fin 2) = zmodTwoSignChar := rfl

/-! ### Producer 3: Order-4 Cyclotomic Family on `ZMod 4` over `ℂ` and Klein Four Family -/

/-- Genuine order-4 complex additive character `ZMod 4 → ℂ` via `x ↦ Complex.I ^ x.val`. -/
noncomputable def zmodFourGenChar : AddChar (ZMod 4) ℂ where
  toFun x := Complex.I ^ x.val
  map_zero_eq_one' := by rw [ZMod.val_zero, pow_zero]
  map_add_eq_mul' x y := by rw [ZMod.val_add, ← Complex.I_pow_eq_pow_mod, pow_add]

@[scoped simp] theorem zmodFourGenChar_apply (x : ZMod 4) : zmodFourGenChar x = Complex.I ^ x.val :=
  rfl

@[scoped simp] theorem zmodFourGenChar_zero : zmodFourGenChar (0 : ZMod 4) = 1 := by
  rw [zmodFourGenChar_apply, ZMod.val_zero, pow_zero]

@[scoped simp] theorem zmodFourGenChar_one : zmodFourGenChar (1 : ZMod 4) = Complex.I := by
  rw [zmodFourGenChar_apply, show (1 : ZMod 4).val = 1 from rfl, pow_one]

@[scoped simp] theorem zmodFourGenChar_two : zmodFourGenChar (2 : ZMod 4) = -1 := by
  rw [zmodFourGenChar_apply, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

@[scoped simp] theorem zmodFourGenChar_three : zmodFourGenChar (3 : ZMod 4) = -Complex.I := by
  rw [zmodFourGenChar_apply, show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three]

private lemma zmodFour_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- `zmodFourGenChar` is a primitive additive character on `ZMod 4`. -/
theorem isPrimitive_zmodFourGenChar : zmodFourGenChar.IsPrimitive := by
  refine AddChar.zmod_char_primitive_of_eq_one_only_at_zero 4 zmodFourGenChar fun a ha ↦ ?_
  rcases zmodFour_cases a with rfl | rfl | rfl | rfl
  · rfl
  · rw [zmodFourGenChar_one] at ha
    have him := congrArg Complex.im ha
    norm_num at him
  · rw [zmodFourGenChar_two] at ha
    norm_num at ha
  · rw [zmodFourGenChar_three] at ha
    have him := congrArg Complex.im ha
    norm_num at him

/-- Producer 3a: Concrete `OrthogonalCharFamily (ZMod 4) ℂ` indexed by `ZMod 4`. -/
noncomputable def zmodFourCharFamily : OrthogonalCharFamily (ZMod 4) ℂ where
  ι := ZMod 4
  trivIdx := 0
  charAt κ := zmodFourGenChar.mulShift κ
  charAt_trivIdx := AddChar.mulShift_zero zmodFourGenChar
  sum_charAt a := by
    have hsum := AddChar.sum_mulShift a isPrimitive_zmodFourGenChar
    simp only [AddChar.mulShift_apply, ZMod.card, apply_ite Nat.cast, Nat.cast_zero] at hsum ⊢
    exact hsum

@[scoped simp]
theorem card_zmodFourCharFamily : Fintype.card zmodFourCharFamily.ι = 4 := ZMod.card 4

/-- Producer 3b: Klein four-group `OrthogonalCharFamily (ZMod 2 × ZMod 2) ℚ` over `ℚ`. -/
def kleinFourCharFamily : OrthogonalCharFamily (ZMod 2 × ZMod 2) ℚ :=
  zmodTwoCharFamily.prod zmodTwoCharFamily

@[scoped simp]
theorem card_kleinFourCharFamily : Fintype.card kleinFourCharFamily.ι = 4 := by
  rw [kleinFourCharFamily, card_prod_idx, card_zmodTwoCharFamily]

/-! ### Sharpness 1: Strict Necessity of Endoscopic `κ ≠ 0` Terms on `ZMod 2` -/

/-- **Endoscopic Necessity Theorem on `ZMod 2`**: when `∀ x ∈ S, inv x = 1` and `∑ weight ≠ 0`,
`unobstructedSum = 0`, yet the principal average `(1 / 2) * ∑ weight ≠ 0` and
`endoscopicDefectSum = -(1 / 2) * ∑ weight ≠ 0`. -/
theorem zmodTwo_pure_obstructed_defect {τ : Type*} {S : Finset τ} {inv : τ → ZMod 2}
    {weight : τ → ℚ} (hinv : ∀ x ∈ S, inv x = 1) (hw : ∑ x ∈ S, weight x ≠ 0) :
    unobstructedSum S inv weight = 0 ∧
      (Fintype.card zmodTwoCharFamily.ι : ℚ)⁻¹ * (∑ x ∈ S, weight x) =
        (1 / 2 : ℚ) * (∑ x ∈ S, weight x) ∧
      (Fintype.card zmodTwoCharFamily.ι : ℚ)⁻¹ * (∑ x ∈ S, weight x) ≠ 0 ∧
      endoscopicDefectSum zmodTwoCharFamily S inv weight =
        -(1 / 2 : ℚ) * (∑ x ∈ S, weight x) ∧
      endoscopicDefectSum zmodTwoCharFamily S inv weight ≠ 0 := by
  have hunob : unobstructedSum S inv weight = 0 := by
    unfold unobstructedSum
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmem := Finset.mem_filter.mp hx
    have h10 : (1 : ZMod 2) = 0 := by
      rw [← hinv x hmem.1]
      exact hmem.2
    exact False.elim (zmodTwo_one_ne_zero h10)
  have hprin_eq :
      (Fintype.card zmodTwoCharFamily.ι : ℚ)⁻¹ * (∑ x ∈ S, weight x) =
        (1 / 2 : ℚ) * (∑ x ∈ S, weight x) := by
    rw [card_zmodTwoCharFamily]
    norm_num
  have hprin_ne : (Fintype.card zmodTwoCharFamily.ι : ℚ)⁻¹ * (∑ x ∈ S, weight x) ≠ 0 := by
    rw [hprin_eq]
    exact mul_ne_zero (by norm_num) hw
  have hdef_eq :
      endoscopicDefectSum zmodTwoCharFamily S inv weight =
        -(1 / 2 : ℚ) * (∑ x ∈ S, weight x) := by
    have hstab := kottwitz_fourier_stabilization zmodTwoCharFamily S inv weight
    rw [hunob, hprin_eq] at hstab
    linarith
  have hdef_ne : endoscopicDefectSum zmodTwoCharFamily S inv weight ≠ 0 := by
    rw [hdef_eq]
    exact mul_ne_zero (by norm_num) hw
  exact ⟨hunob, hprin_eq, hprin_ne, hdef_eq, hdef_ne⟩

/-- Explicit ground witness triple set `Finset.univ : Finset (Fin 2)`. -/
def zmodTwoObstructedWitnessSet : Finset (Fin 2) := Finset.univ

/-- Constant non-trivial obstruction invariant `x ↦ (1 : ZMod 2)` on `Fin 2`. -/
def zmodTwoObstructedWitnessInv : Fin 2 → ZMod 2 := fun _ ↦ 1

/-- Unit point-counting weight `x ↦ (1 : ℚ)` on `Fin 2` (total weight `2`). -/
def zmodTwoObstructedWitnessWeight : Fin 2 → ℚ := fun _ ↦ 1

/-- Concrete numerical verification of the `ZMod 2` endoscopic sharpness witness:
`unobstructedSum = 0`, principal average `= 1 ≠ 0`, and `endoscopicDefectSum = -1 ≠ 0`. -/
theorem zmodTwoObstructedWitness_sharpness :
    unobstructedSum zmodTwoObstructedWitnessSet zmodTwoObstructedWitnessInv
        zmodTwoObstructedWitnessWeight = 0 ∧
      (Fintype.card zmodTwoCharFamily.ι : ℚ)⁻¹ *
          (∑ x ∈ zmodTwoObstructedWitnessSet, zmodTwoObstructedWitnessWeight x) = 1 ∧
      endoscopicDefectSum zmodTwoCharFamily zmodTwoObstructedWitnessSet
          zmodTwoObstructedWitnessInv zmodTwoObstructedWitnessWeight = -1 := by
  have hsum : ∑ x ∈ zmodTwoObstructedWitnessSet, zmodTwoObstructedWitnessWeight x = 2 := by
    unfold zmodTwoObstructedWitnessSet zmodTwoObstructedWitnessWeight
    norm_num
  have hsum_ne : ∑ x ∈ zmodTwoObstructedWitnessSet, zmodTwoObstructedWitnessWeight x ≠ 0 := by
    rw [hsum]
    norm_num
  have hmain := zmodTwo_pure_obstructed_defect (S := zmodTwoObstructedWitnessSet)
    (inv := zmodTwoObstructedWitnessInv) (weight := zmodTwoObstructedWitnessWeight)
    (fun _ _ ↦ rfl) hsum_ne
  refine ⟨hmain.1, ?_, ?_⟩
  · rw [hmain.2.1, hsum]
    norm_num
  · rw [hmain.2.2.2.1, hsum]
    norm_num

/-! ### Sharpness 2: Non-Real Individual `κ`-Sums and Phase Cancellation on `ZMod 4` -/

/-- Invariant assignment `![1, 2]` on `Fin 2` valued in `ZMod 4`. -/
def zmodFourPhaseWitnessInv : Fin 2 → ZMod 4 := ![1, 2]

/-- Complex orbital weights `![2, 1]` on `Fin 2`. -/
def zmodFourPhaseWitnessWeight : Fin 2 → ℂ := ![2, 1]

/-- **Complex Endoscopic Phase Cancellation Witness on `ZMod 4`**: the `κ = 1` twisted sum has
non-zero imaginary part `2`, yet summing over `ZMod 4` yields `unobstructedSum = 0` with
`endoscopicDefectSum = -3 / 4`. -/
theorem zmodFour_complex_phase_cancellation :
    (kappaTwistedSum zmodFourCharFamily (1 : ZMod 4) Finset.univ
        zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight).im = 2 ∧
      unobstructedSum Finset.univ zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight = 0 ∧
      endoscopicDefectSum zmodFourCharFamily Finset.univ
        zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight = -(3 / 4 : ℂ) := by
  have htwist1 :
      kappaTwistedSum zmodFourCharFamily (1 : ZMod 4) Finset.univ
          zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight = 2 * Complex.I - 1 := by
    unfold kappaTwistedSum zmodFourCharFamily zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight
    rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, one_mul, one_mul]
    rw [zmodFourGenChar_one, zmodFourGenChar_two]
    ring
  have hunob :
      unobstructedSum Finset.univ zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight = 0 := by
    unfold unobstructedSum zmodFourPhaseWitnessInv
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmem := (Finset.mem_filter.mp hx).2
    rcases finTwo_eq_zero_or_one x with rfl | rfl
    · exact False.elim ((by decide : (1 : ZMod 4) ≠ 0) hmem)
    · exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) hmem)
  have htot : ∑ x : Fin 2, zmodFourPhaseWitnessWeight x = 3 := by
    unfold zmodFourPhaseWitnessWeight
    rw [Fin.sum_univ_two]
    norm_num
  have hdef :
      endoscopicDefectSum zmodFourCharFamily Finset.univ
          zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight = -(3 / 4 : ℂ) := by
    have hstab := kottwitz_fourier_stabilization zmodFourCharFamily Finset.univ
      zmodFourPhaseWitnessInv zmodFourPhaseWitnessWeight
    rw [hunob, card_zmodFourCharFamily, htot] at hstab
    linear_combination -hstab
  refine ⟨?_, hunob, hdef⟩
  rw [htwist1]
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im,
    Complex.im_ofNat, Complex.I_re, Complex.one_im]
  norm_num

/-! ### Sharpness 3: Domain Necessity (`ZMod 8`) and Cyclotomic Necessity (`ZMod 4` over `ℚ`) -/

/-- Nontrivial character `ZMod 2 → ZMod 8` (`0 ↦ 1`, `1 ↦ 5`) over a ring with zero divisors. -/
def zmodTwoToZModEightChar : AddChar (ZMod 2) (ZMod 8) where
  toFun x := if x = 0 then 1 else 5
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by
    fin_cases a
    · fin_cases b
      · decide
      · decide
    · fin_cases b
      · decide
      · decide

/-- Sharpness of `[IsDomain K]`: `zmodTwoToZModEightChar ≠ 1` yet its sum on `ZMod 2` is `6 ≠ 0`. -/
theorem zmodTwoToZModEight_sum_ne_zero :
    zmodTwoToZModEightChar ≠ 1 ∧
      ∑ a : ZMod 2, zmodTwoToZModEightChar a = (6 : ZMod 8) ∧
      ∑ a : ZMod 2, zmodTwoToZModEightChar a ≠ 0 := by
  have hne : zmodTwoToZModEightChar ≠ 1 := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    have h51 : (5 : ZMod 8) ≠ 1 := by decide
    exact h51 h1
  have hsum : ∑ a : ZMod 2, zmodTwoToZModEightChar a = (6 : ZMod 8) := by decide
  refine ⟨hne, hsum, ?_⟩
  rw [hsum]
  decide

/-- Every rational additive character `ψ : AddChar (ZMod 4) ℚ` satisfies `ψ 2 = 1`. -/
theorem addChar_zmodFour_rat_apply_two (ψ : AddChar (ZMod 4) ℚ) :
    ψ (2 : ZMod 4) = 1 := by
  have hfour : ψ (4 • (1 : ZMod 4)) = 1 := by
    have h0 : (4 : ℕ) • (1 : ZMod 4) = 0 := by decide
    rw [h0, AddChar.map_zero_eq_one]
  rw [AddChar.map_nsmul_eq_pow] at hfour
  have hfac : (ψ 1 ^ 2 - 1) * (ψ 1 ^ 2 + 1) = 0 := by linear_combination hfour
  have hpos : ψ 1 ^ 2 + 1 ≠ 0 := by
    have hnn : (0 : ℚ) ≤ ψ 1 ^ 2 := sq_nonneg (ψ 1)
    linarith
  have hsq : ψ 1 ^ 2 = 1 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exact False.elim (hpos h2)
  have htwo : (2 : ZMod 4) = 1 + 1 := by decide
  rw [htwo, AddChar.map_add_eq_mul]
  linear_combination hsq

/-- **Cyclotomic Field Necessity**: `OrthogonalCharFamily (ZMod 4) ℚ` is empty (`IsEmpty`), whereas
`zmodFourCharFamily` over `ℂ` and `kleinFourCharFamily` on `ZMod 2 × ZMod 2` over `ℚ` exist. -/
theorem isEmpty_orthogonalCharFamily_zmodFour_rat :
    IsEmpty (OrthogonalCharFamily (ZMod 4) ℚ) := by
  refine ⟨fun F ↦ ?_⟩
  have hne : (2 : ZMod 4) ≠ 0 := by decide
  have hzero : ∑ κ : F.ι, F.charAt κ (2 : ZMod 4) = 0 := sum_charAt_of_ne_zero F hne
  have hall : ∀ κ : F.ι, F.charAt κ (2 : ZMod 4) = 1 := fun κ ↦
    addChar_zmodFour_rat_apply_two (F.charAt κ)
  simp_rw [hall] at hzero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hzero
  exact card_idx_cast_ne_zero F hzero

end GroundProducersAndSharpness

end KottwitzObstruction
