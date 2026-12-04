module

public import PaperLib.Algebra.Order.CircularExtension.BoundedEuler
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.Bordered.Orientation

/-!
# Mann–Wolff Rigidity of Circle Actions of Oriented Punctured Mapping Class Groups

Canonical megatheorem pillar leaf establishing the Mann–Wolff rigidity theorem for faithful
orientation-preserving circle actions of the oriented punctured mapping class group
$\mathrm{Mod}^+(\Sigma_{g,1})$ ($g \ge 2$), together with its bounded Euler class rigidity
corollaries and base cases under standard Lean axioms and hypothesis-sharpness counterexamples.

## Main declarations

- `PaperLib.TopologicalSpace.mannWolff_circleAction_semiconj`: Mann–Wolff circle action rigidity for
  `orientedPuncturedMod g` ($g \ge 2$).
- `PaperLib.TopologicalSpace.boundedEulerClassInt_eq_or_eq_neg_of_injective`,
  `PaperLib.TopologicalSpace.boundedEulerClassReal_eq_or_eq_neg_of_injective`: bounded Euler class
  rigidity in $H_b^2(\mathrm{Mod}^+(\Sigma_{g,1}); \mathbb{Z})$ and
  $H_b^2(\mathrm{Mod}^+(\Sigma_{g,1}); \mathbb{R})$.
- `PaperLib.TopologicalSpace.isCircleActionSemiconj_trivial_group`: base case under standard Lean
  axioms on `Subsingleton` groups.
- `PaperLib.TopologicalSpace.not_isCircleActionSemiconj_one_unitsIntHalfTurnAction_comp`,
  `PaperLib.TopologicalSpace.exists_not_isCircleActionSemiconj_puncturedMappingClassGroup`,
  `PaperLib.TopologicalSpace.exists_not_isCircleActionSemiconj_zmodTen`: sharpness in Lean with
  standard axioms counterexamples showing that `Function.Injective` cannot be dropped (modeling the
  nontrivial finite abelian quotient at $g = 2$ and the orientation character on
  $\mathrm{Mod}^\pm(\Sigma_{g,1})$).
- `PaperLib.TopologicalSpace.exists_injective_not_isCircleActionSemiconj_reverseCircleAction`:
  sharpness in standard Lean axioms counterexample on `Multiplicative (ZMod 3)` showing that the
  orientation-reversal branch `Order.Circular.reverseCircleAction` cannot be omitted.
-/

public section

open CircleDeg1Lift Order.Circular TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. Canonical Megatheorem: Mann–Wolff Circle Action Rigidity -/

/-- **Mann–Wolff Circle Action Rigidity** (Kathryn Mann & Maxime Wolff,
*Rigidity of mapping class group actions on $S^1$*, Geometry & Topology 24 (2020), no. 3,
1211–1223, Theorem 1.1): for every genus $g \ge 2$, any two injective orientation-preserving
circle actions $\rho_1, \rho_2 : \mathrm{Mod}^+(\Sigma_{g,1}) \hookrightarrow
\mathrm{Homeo}_+(\mathbb{R}/\mathbb{Z})$ are semiconjugate up to orientation reversal, i.e.,
either $\rho_1$ is semiconjugate to $\rho_2$ or $\rho_1$ is semiconjugate to
`Order.Circular.reverseCircleAction ρ₂`. -/
megatheorem mannWolff_circleAction_semiconj (g : ℕ) (hg : 2 ≤ g)
    (ρ₁ ρ₂ : orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (hρ₁ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ x))
    (hρ₂ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ x))
    (hinj₁ : Function.Injective ρ₁) (hinj₂ : Function.Injective ρ₂) :
    IsCircleActionSemiconj ρ₁ ρ₂ ∨ IsCircleActionSemiconj ρ₁ (reverseCircleAction ρ₂)

/-! ### 2. Standard Bounded Euler Class Rigidity Corollaries -/

/-- For every genus $g \ge 2$, any two injective orientation-preserving circle actions of
`orientedPuncturedMod g` have equal or opposite integral bounded Euler classes in
$H_b^2(\mathrm{Mod}^+(\Sigma_{g,1}); \mathbb{Z})$. -/
@[megatheorem_corollary]
theorem boundedEulerClassInt_eq_or_eq_neg_of_injective (g : ℕ) (hg : 2 ≤ g)
    (ρ₁ ρ₂ : orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (hρ₁ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ x))
    (hρ₂ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ x))
    (hinj₁ : Function.Injective ρ₁) (hinj₂ : Function.Injective ρ₂) :
    boundedEulerClassInt ρ₁ hρ₁ = boundedEulerClassInt ρ₂ hρ₂ ∨
      boundedEulerClassInt ρ₁ hρ₁ = -boundedEulerClassInt ρ₂ hρ₂ := by
  rcases mannWolff_circleAction_semiconj g hg ρ₁ ρ₂ hρ₁ hρ₂ hinj₁ hinj₂ with hsem | hrev
  · exact Or.inl (boundedEulerClassInt_eq_of_isCircleActionSemiconj hρ₁ hρ₂ hsem)
  · right
    rw [boundedEulerClassInt_eq_of_isCircleActionSemiconj hρ₁
      (isOrientationPreservingCircleHomeo_reverseCircleAction ρ₂ hρ₂) hrev,
      boundedEulerClassInt_reverseCircleAction ρ₂ hρ₂]

/-- For every genus $g \ge 2$, any two injective orientation-preserving circle actions of
`orientedPuncturedMod g` have equal or opposite real bounded Euler classes in
$H_b^2(\mathrm{Mod}^+(\Sigma_{g,1}); \mathbb{R})$. -/
@[megatheorem_corollary]
theorem boundedEulerClassReal_eq_or_eq_neg_of_injective (g : ℕ) (hg : 2 ≤ g)
    (ρ₁ ρ₂ : orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (hρ₁ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ x))
    (hρ₂ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ x))
    (hinj₁ : Function.Injective ρ₁) (hinj₂ : Function.Injective ρ₂) :
    boundedEulerClassReal ρ₁ hρ₁ = boundedEulerClassReal ρ₂ hρ₂ ∨
      boundedEulerClassReal ρ₁ hρ₁ = -boundedEulerClassReal ρ₂ hρ₂ := by
  rcases mannWolff_circleAction_semiconj g hg ρ₁ ρ₂ hρ₁ hρ₂ hinj₁ hinj₂ with hsem | hrev
  · exact Or.inl (boundedEulerClassReal_eq_of_isCircleActionSemiconj hρ₁ hρ₂ hsem)
  · right
    rw [boundedEulerClassReal_eq_of_isCircleActionSemiconj hρ₁
      (isOrientationPreservingCircleHomeo_reverseCircleAction ρ₂ hρ₂) hrev,
      boundedEulerClassReal_reverseCircleAction ρ₂ hρ₂]

/-! ### 3. Base Case (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

/-- Base case (under standard Lean axioms) on a trivial (`Subsingleton`) group: any two circle
actions are
semiconjugate. -/
theorem isCircleActionSemiconj_trivial_group {G : Type*} [Group G] [Subsingleton G]
    (ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsCircleActionSemiconj ρ₁ ρ₂ :=
  ⟨1, fun g ↦ ⟨1, 1, by rw [Subsingleton.elim g 1, map_one, map_one],
    by rw [Subsingleton.elim g 1, map_one, map_one], fun _ ↦ rfl⟩⟩

private lemma not_semiconj_one_of_eq_halfTurn {G : Type*} [Group G]
    (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) {g₀ : G}
    (hg₀ : ρ g₀ = toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ)))) :
    ¬ IsCircleActionSemiconj (1 : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) ρ := by
  rintro ⟨H, hH⟩
  obtain ⟨F₁, F₂, hF₁, hF₂, hcomm⟩ := hH g₀
  obtain ⟨k, hk⟩ := (toUnitAddCircleHomeo_eq_one_iff F₁).mp (hF₁.trans (MonoidHom.one_apply g₀))
  set T : Units CircleDeg1Lift := translate (Multiplicative.ofAdd (1 / 2 : ℝ))
  have hdiff : toUnitAddCircleHomeo (F₂ * T⁻¹) = 1 := by
    rw [map_mul, map_inv, hF₂, hg₀, mul_inv_cancel]
  obtain ⟨m, hm⟩ := (toUnitAddCircleHomeo_eq_one_iff (F₂ * T⁻¹)).mp hdiff
  have hF₂_eq : F₂ = intShiftHom (Multiplicative.ofAdd m) * T := by rw [← hm, inv_mul_cancel_right]
  have h0 := hcomm 0
  rw [hk, hF₂_eq] at h0
  change H ((intShiftHom (Multiplicative.ofAdd k) : CircleDeg1Lift) 0) =
    (intShiftHom (Multiplicative.ofAdd m) : CircleDeg1Lift) ((T : CircleDeg1Lift) (H 0)) at h0
  rw [intShiftHom_apply, intShiftHom_apply, add_zero] at h0
  have hH_add : H (k : ℝ) = H 0 + (k : ℝ) := by simpa only [zero_add] using H.map_add_int 0 k
  have hT_apply : (T : CircleDeg1Lift) (H 0) = (1 / 2 : ℝ) + H 0 :=
    translate_apply (1 / 2 : ℝ) (H 0)
  rw [hH_add, hT_apply] at h0
  have h2 : (2 * (k - m) : ℤ) = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * (k - m) : ℤ) : ℝ) = (1 : ℝ))
  omega

private lemma reverseCircleAction_halfTurn_eq {G : Type*} [Group G]
    (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) {g₀ : G}
    (hg₀ : ρ g₀ = toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ)))) :
    reverseCircleAction ρ g₀ =
      toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [reverseCircleAction_apply, hg₀]
  change -(toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ)))
      (-(x : UnitAddCircle))) =
    toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) (x : UnitAddCircle)
  rw [← QuotientAddGroup.mk_neg, toUnitAddCircleHomeo_coe, toUnitAddCircleHomeo_coe,
    ← QuotientAddGroup.mk_neg]
  change ((-(1 / 2 + -x) : ℝ) : UnitAddCircle) = ((1 / 2 + x : ℝ) : UnitAddCircle)
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨-1, by norm_num; ring⟩

/-- Sharpness (under standard Lean axioms) criterion for injectivity: for any group `G` admitting a
homomorphism
`q : G →* ℤˣ` hitting `-1`, the trivial action `1` and the half-turn pullback
`Order.Circular.unitsIntHalfTurnAction.comp q` are not semiconjugate even up to orientation
reversal. -/
theorem not_isCircleActionSemiconj_one_unitsIntHalfTurnAction_comp
    {G : Type*} [Group G] (q : G →* ℤˣ) (hq : ∃ g₀ : G, q g₀ = -1) :
    ¬ IsCircleActionSemiconj (1 : G →* (UnitAddCircle ≃ₜ UnitAddCircle))
        (unitsIntHalfTurnAction.comp q) ∧
      ¬ IsCircleActionSemiconj (1 : G →* (UnitAddCircle ≃ₜ UnitAddCircle))
        (reverseCircleAction (unitsIntHalfTurnAction.comp q)) := by
  obtain ⟨g₀, hg₀⟩ := hq
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hval : (unitsIntHalfTurnAction.comp q) g₀ =
      toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) := by
    rw [MonoidHom.comp_apply, hg₀, unitsIntHalfTurnAction_def]
    simp only [hne, ↓reduceIte]
  exact ⟨not_semiconj_one_of_eq_halfTurn _ hval,
    not_semiconj_one_of_eq_halfTurn _ (reverseCircleAction_halfTurn_eq _ hval)⟩

/-- Sharpness (under standard Lean axioms) on `Homeomorph.MappingClassGroup (StandardSurface g 0
  1)`:
without
injectivity, the extended punctured mapping class group admits two orientation-preserving circle
actions (trivial vs. half-turn through `puncturedOrientationHom g`) that are not semiconjugate
even up to orientation reversal. -/
theorem exists_not_isCircleActionSemiconj_puncturedMappingClassGroup (g : ℕ) :
    ∃ (ρ₁ ρ₂ : Homeomorph.MappingClassGroup (StandardSurface g 0 1) →*
        (UnitAddCircle ≃ₜ UnitAddCircle)),
      (∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ x)) ∧
      (∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ x)) ∧
      ¬ Function.Injective ρ₁ ∧
      ¬ IsCircleActionSemiconj ρ₁ ρ₂ ∧
      ¬ IsCircleActionSemiconj ρ₁ (reverseCircleAction ρ₂) := by
  have hnot := not_isCircleActionSemiconj_one_unitsIntHalfTurnAction_comp
    (puncturedOrientationHom g) ⟨conjReflPunctured g, puncturedOrientationHom_conjReflPunctured g⟩
  refine ⟨1, unitsIntHalfTurnAction.comp (puncturedOrientationHom g),
    fun _ ↦ (mem_range_toUnitAddCircleHomeo_iff _).mp ⟨1, map_one _⟩,
    fun _ ↦ isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction _,
    fun hinj ↦ ?_, hnot.1, hnot.2⟩
  have hsign := congrArg (puncturedOrientationHom g)
    (hinj (a₁ := conjReflPunctured g) (a₂ := 1) rfl)
  rw [puncturedOrientationHom_conjReflPunctured, map_one] at hsign
  exact (by decide : (-1 : ℤˣ) ≠ 1) hsign

private def zmodTenParityHom : Multiplicative (ZMod 10) →* ℤˣ where
  toFun x := (-1 : ℤˣ) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have hpow : ∀ n : ℕ, (-1 : ℤˣ) ^ (n % 10) = (-1 : ℤˣ) ^ n := fun n ↦ by
      have h10 : ((-1 : ℤˣ) ^ 10) = 1 := by decide
      calc (-1 : ℤˣ) ^ (n % 10)
          = ((-1 : ℤˣ) ^ 10) ^ (n / 10) * (-1 : ℤˣ) ^ (n % 10) := by rw [h10, one_pow, one_mul]
        _ = (-1 : ℤˣ) ^ (10 * (n / 10) + n % 10) := by rw [pow_add, pow_mul]
        _ = (-1 : ℤˣ) ^ n := by rw [Nat.div_add_mod]
    change (-1 : ℤˣ) ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod 10).val) =
      (-1 : ℤˣ) ^ (Multiplicative.toAdd x).val * (-1 : ℤˣ) ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, hpow, pow_add]

/-- Sharpness (under standard Lean axioms) modeling the $g = 2$ abelianization quotient
$\mathrm{Mod}^+(\Sigma_{2,1})^{\mathrm{ab}} \cong \mathbb{Z}/10\mathbb{Z}$: there exist two
non-injective orientation-preserving circle actions of `Multiplicative (ZMod 10)` that are not
semiconjugate even up to orientation reversal. -/
theorem exists_not_isCircleActionSemiconj_zmodTen :
    ∃ (ρ₁ ρ₂ : Multiplicative (ZMod 10) →* (UnitAddCircle ≃ₜ UnitAddCircle)),
      (∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ x)) ∧
      (∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ x)) ∧
      ¬ Function.Injective ρ₁ ∧ ¬ Function.Injective ρ₂ ∧
      ¬ IsCircleActionSemiconj ρ₁ ρ₂ ∧
      ¬ IsCircleActionSemiconj ρ₁ (reverseCircleAction ρ₂) := by
  have h1 : zmodTenParityHom (Multiplicative.ofAdd (1 : ZMod 10)) = -1 := by decide
  have hnot := not_isCircleActionSemiconj_one_unitsIntHalfTurnAction_comp zmodTenParityHom
    ⟨Multiplicative.ofAdd (1 : ZMod 10), h1⟩
  refine ⟨1, unitsIntHalfTurnAction.comp zmodTenParityHom,
    fun _ ↦ (mem_range_toUnitAddCircleHomeo_iff _).mp ⟨1, map_one _⟩,
    fun _ ↦ isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction _,
    fun hinj ↦ (by decide : (1 : ZMod 10) ≠ 0)
      (Multiplicative.ofAdd.injective (hinj (a₁ := Multiplicative.ofAdd (1 : ZMod 10))
        (a₂ := Multiplicative.ofAdd (0 : ZMod 10)) rfl)),
    fun hinj ↦ ?_, hnot.1, hnot.2⟩
  have h2 : zmodTenParityHom (Multiplicative.ofAdd (2 : ZMod 10)) = 1 := by decide
  have h20 : Multiplicative.ofAdd (2 : ZMod 10) = Multiplicative.ofAdd (0 : ZMod 10) :=
    hinj (by simp [h2])
  exact (by decide : (2 : ZMod 10) ≠ 0) (Multiplicative.ofAdd.injective h20)

private noncomputable def zmodThreeLift (x : Multiplicative (ZMod 3)) : Units CircleDeg1Lift :=
  translate (Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℝ) / 3))

private lemma zmodThreeLift_apply (x : Multiplicative (ZMod 3)) (t : ℝ) :
    (zmodThreeLift x : CircleDeg1Lift) t = ((Multiplicative.toAdd x).val : ℝ) / 3 + t :=
  translate_apply _ t

private noncomputable def zmodThreeThirdTurnAction :
    Multiplicative (ZMod 3) →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun x := toUnitAddCircleHomeo (zmodThreeLift x)
  map_one' := by
    change toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (((0 : ZMod 3).val : ℝ) / 3))) = 1
    simp
  map_mul' x y := by
    rw [← map_mul]
    have hdiff : toUnitAddCircleHomeo
        (zmodThreeLift (x * y) * (zmodThreeLift x * zmodThreeLift y)⁻¹) = 1 := by
      rw [toUnitAddCircleHomeo_eq_one_iff]
      set a : ℕ := (Multiplicative.toAdd x).val; set b : ℕ := (Multiplicative.toAdd y).val
      have hab : (Multiplicative.toAdd (x * y)).val = (a + b) % 3 := ZMod.val_add _ _
      refine ⟨-(((a + b) / 3 : ℕ) : ℤ), ?_⟩
      dsimp only [zmodThreeLift]
      rw [hab, ← map_mul, ← map_inv, ← map_mul, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add,
        intShiftHom_ofAdd]
      congr 2
      have hdiv : (a : ℝ) + (b : ℝ) =
          3 * (((a + b) / 3 : ℕ) : ℝ) + (((a + b) % 3 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (a + b) 3).symm
      change (((a + b) % 3 : ℕ) : ℝ) / 3 + -((a : ℝ) / 3 + (b : ℝ) / 3) =
        ((-(((a + b) / 3 : ℕ) : ℤ) : ℤ) : ℝ)
      rw [Int.cast_neg, Int.cast_natCast]; linarith
    have hmul := congrArg (· * toUnitAddCircleHomeo (zmodThreeLift x * zmodThreeLift y)) hdiff
    simpa only [map_mul, map_inv, inv_mul_cancel_right, one_mul] using hmul

/-- Sharpness (under standard Lean axioms) of the orientation-reversal branch: `Multiplicative (ZMod
3)` admits an
injective orientation-preserving circle action whose integral bounded Euler class is not
$2$-torsion (`e_b^ℤ(ρ) ≠ -e_b^ℤ(ρ)`), so `ρ` is not semiconjugate to `reverseCircleAction ρ`
even though it is semiconjugate to `reverseCircleAction (reverseCircleAction ρ)`. -/
theorem exists_injective_not_isCircleActionSemiconj_reverseCircleAction :
    ∃ (ρ : Multiplicative (ZMod 3) →* (UnitAddCircle ≃ₜ UnitAddCircle))
      (hρ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (ρ x)),
      Function.Injective ρ ∧
      boundedEulerClassInt ρ hρ ≠ -boundedEulerClassInt ρ hρ ∧
      ¬ IsCircleActionSemiconj ρ (reverseCircleAction ρ) ∧
      IsCircleActionSemiconj ρ (reverseCircleAction (reverseCircleAction ρ)) := by
  have hρ : ∀ x, Dynamics.IsOrientationPreservingCircleHomeo (zmodThreeThirdTurnAction x) :=
    fun x ↦ (mem_range_toUnitAddCircleHomeo_iff _).mp ⟨zmodThreeLift x, rfl⟩
  have hinj : Function.Injective zmodThreeThirdTurnAction := by
    intro x y hxy
    have h0 := DFunLike.congr_fun hxy (0 : UnitAddCircle)
    change ((zmodThreeLift x : CircleDeg1Lift) 0 : UnitAddCircle) =
      ((zmodThreeLift y : CircleDeg1Lift) 0 : UnitAddCircle) at h0
    rw [zmodThreeLift_apply, zmodThreeLift_apply, add_zero, add_zero,
      UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at h0
    obtain ⟨k, hk⟩ := h0
    have hxa : (Multiplicative.toAdd x).val < 3 := ZMod.val_lt _
    have hya : (Multiplicative.toAdd y).val < 3 := ZMod.val_lt _
    have hk_eq : ((Multiplicative.toAdd x).val : ℤ) - ((Multiplicative.toAdd y).val : ℤ) =
        3 * k := by
      exact_mod_cast (by push_cast; linarith :
        ((((Multiplicative.toAdd x).val : ℤ) - ((Multiplicative.toAdd y).val : ℤ) : ℤ) : ℝ) =
          ((3 * k : ℤ) : ℝ))
    exact Multiplicative.toAdd.injective (ZMod.val_injective 3 (by omega))
  have hne_neg : boundedEulerClassInt zmodThreeThirdTurnAction hρ ≠
      -boundedEulerClassInt zmodThreeThirdTurnAction hρ := by
    intro heq
    rw [boundedEulerClassInt_def, ← boundedCohomologyClassInt_neg,
      boundedCohomologyClassInt_eq_iff] at heq
    obtain ⟨d, _, _, hcob⟩ := heq
    have hcan : ∀ x : Multiplicative (ZMod 3),
        canonicalCircleLift zmodThreeThirdTurnAction hρ x = zmodThreeLift x :=
      fun x ↦ (eq_canonicalCircleLift_of_mem_Ico (ρ := zmodThreeThirdTurnAction) (hρ := hρ) rfl
        (by rw [zmodThreeLift_apply, add_zero]; positivity)
        (by
          rw [zmodThreeLift_apply, add_zero]
          have hcast : ((Multiplicative.toAdd x).val : ℝ) < 3 := by exact_mod_cast ZMod.val_lt _
          linarith)).symm
    set g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    set g2 : Multiplicative (ZMod 3) := Multiplicative.ofAdd (2 : ZMod 3)
    have h11 : g1 * g1 = g2 := by decide
    have h12 : g1 * g2 = 1 := by decide
    have hv1 : (Multiplicative.toAdd g1).val = 1 := by decide
    have hv2 : (Multiplicative.toAdd g2).val = 2 := by decide
    have hc11 : eulerCocycleInt zmodThreeThirdTurnAction hρ g1 g1 = 0 := by
      rw [eulerCocycleInt_def, hcan g1, zmodThreeLift_apply, zmodThreeLift_apply, hv1]
      exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    have hc12 : eulerCocycleInt zmodThreeThirdTurnAction hρ g1 g2 = 1 := by
      rw [eulerCocycleInt_def, hcan g1, hcan g2, zmodThreeLift_apply, zmodThreeLift_apply,
        hv1, hv2]
      norm_num
    have e0 := hcob g1 1; rw [mul_one, eulerCocycleInt_one_right] at e0
    have e1 := hcob g1 g1; rw [h11, hc11] at e1
    have e2 := hcob g1 g2; rw [h12, hc12] at e2
    omega
  refine ⟨zmodThreeThirdTurnAction, hρ, hinj, hne_neg, fun hsem ↦ hne_neg ?_, ?_⟩
  · exact (boundedEulerClassInt_eq_of_isCircleActionSemiconj hρ
      (isOrientationPreservingCircleHomeo_reverseCircleAction _ hρ) hsem).trans
      (boundedEulerClassInt_reverseCircleAction _ hρ)
  · rw [reverseCircleAction_reverseCircleAction]
    exact isCircleActionSemiconj_refl zmodThreeThirdTurnAction hρ

end PaperLib.TopologicalSpace
