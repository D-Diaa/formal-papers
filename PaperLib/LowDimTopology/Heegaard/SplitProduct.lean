module

public import PaperLib.GroupTheory.SpecificGroups.GeneralLinearTwo.Presentation
public import PaperLib.LinearAlgebra.BilinearForm.Transvection

/-!
# Symplectic Lagrangian Splitting and Algebraic Split Product for Heegaard Splittings

This module formalizes the genus-$g$ symplectic intersection form on the first integral homology
$\mathbb{Z}^{2g}$ of a closed orientable surface in paired meridian/longitude coordinates
$(a_0, x_0, \dots, a_{g-1}, x_{g-1})$, the complementary Lagrangian projections onto the two
handlebody kernels $L_1 = \mathrm{span}(x_0, \dots, x_{g-1})$ and
$L_2 = \mathrm{span}(a_0, \dots, a_{g-1})$, the intrinsic algebraic split product
$$\mathrm{split}(v) = \omega_g(p_2(v), p_1(v)) = \sum_{i=0}^{g-1} a_i x_i,$$
its characterization as the diagonal of any Seifert or surface-linking bilinear form vanishing on
the handlebody kernels, its invariance under handlebody block automorphisms
$\mathrm{diag}(A, (A^{\mathsf{T}})^{-1})$ and handlebody exchange, its transformation laws under
symplectic transvections, and its genus-$2$ identification with
`PaperLib.Matrix.GeneralLinearGroup.splitProductVec` and
`PaperLib.Matrix.GeneralLinearGroup.goeritzBlock`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Heegaard

open scoped Matrix

/-- Even coordinate index $2i \in \mathrm{Fin}(2g)$ for $i \in \mathrm{Fin}\,g$. -/
@[expose] def evenIdx (g : ℕ) (i : Fin g) : Fin (2 * g) := ⟨2 * i.1, by omega⟩

/-- Odd coordinate index $2i + 1 \in \mathrm{Fin}(2g)$ for $i \in \mathrm{Fin}\,g$. -/
@[expose] def oddIdx (g : ℕ) (i : Fin g) : Fin (2 * g) := ⟨2 * i.1 + 1, by omega⟩

@[simp] theorem evenIdx_val (g : ℕ) (i : Fin g) : (evenIdx g i).1 = 2 * i.1 := rfl

@[simp] theorem oddIdx_val (g : ℕ) (i : Fin g) : (oddIdx g i).1 = 2 * i.1 + 1 := rfl

@[simp] theorem evenIdx_two_zero : evenIdx 2 0 = 0 := rfl

@[simp] theorem oddIdx_two_zero : oddIdx 2 0 = 1 := rfl

@[simp] theorem evenIdx_two_one : evenIdx 2 1 = 2 := rfl

@[simp] theorem oddIdx_two_one : oddIdx 2 1 = 3 := rfl

private def parityEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (2 * g) where
  toFun
    | Sum.inl i => evenIdx g i
    | Sum.inr i => oddIdx g i
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv s := by
    rcases s with i | i
    · have hmod : (evenIdx g i).1 % 2 = 0 := by simp [evenIdx]
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]
      ext; dsimp [evenIdx]; omega
    · have hmod : (oddIdx g i).1 % 2 ≠ 0 := by simp [oddIdx]
      simp only [hmod, ↓reduceIte, Sum.inr.injEq]
      ext; dsimp [oddIdx]; omega
  right_inv k := by
    by_cases h : k.1 % 2 = 0
    · simp only [h, ↓reduceIte]; ext; simp [evenIdx]; omega
    · simp only [h, ↓reduceIte]; ext; simp [oddIdx]; omega

private lemma parityEquiv_symm_even (g : ℕ) (i : Fin g) :
    (parityEquiv g).symm (evenIdx g i) = Sum.inl i :=
  (parityEquiv g).symm_apply_apply (Sum.inl i)

private lemma parityEquiv_symm_odd (g : ℕ) (i : Fin g) :
    (parityEquiv g).symm (oddIdx g i) = Sum.inr i :=
  (parityEquiv g).symm_apply_apply (Sum.inr i)

/-! ### Standard Symplectic Form and Handlebody Lagrangian Projections -/

/-- The standard symplectic intersection form on $\mathbb{Z}^{2g}$ in paired meridian/longitude
coordinates $(a_0, x_0, \dots, a_{g-1}, x_{g-1})$:
$$\omega_g(u, v) = \sum_{i=0}^{g-1} \bigl(u(2i) v(2i+1) - u(2i+1) v(2i)\bigr).$$ -/
def heegaardSympForm (g : ℕ) (u v : Fin (2 * g) → ℤ) : ℤ :=
  ∑ i : Fin g, (u (evenIdx g i) * v (oddIdx g i) - u (oddIdx g i) * v (evenIdx g i))

/-- Definitional unfolding of `Heegaard.heegaardSympForm`. -/
theorem heegaardSympForm_def (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g u v =
      ∑ i : Fin g, (u (evenIdx g i) * v (oddIdx g i) - u (oddIdx g i) * v (evenIdx g i)) := by
  rfl

@[simp, grind =] theorem heegaardSympForm_zero_left (g : ℕ) (v : Fin (2 * g) → ℤ) :
    heegaardSympForm g 0 v = 0 := by
  simp [heegaardSympForm]

@[simp, grind =] theorem heegaardSympForm_zero_right (g : ℕ) (u : Fin (2 * g) → ℤ) :
    heegaardSympForm g u 0 = 0 := by
  simp [heegaardSympForm]

@[simp, grind =] theorem heegaardSympForm_self (g : ℕ) (v : Fin (2 * g) → ℤ) :
    heegaardSympForm g v v = 0 := by
  simp only [heegaardSympForm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ring

/-- Skew-symmetry $\omega_g(u, v) = -\omega_g(v, u)$ of `heegaardSympForm`. -/
theorem heegaardSympForm_skew (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g u v = -heegaardSympForm g v u := by
  simp only [heegaardSympForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left additivity of `heegaardSympForm`. -/
theorem heegaardSympForm_add_left (g : ℕ) (u₁ u₂ v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (u₁ + u₂) v = heegaardSympForm g u₁ v + heegaardSympForm g u₂ v := by
  simp only [heegaardSympForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right additivity of `heegaardSympForm`. -/
theorem heegaardSympForm_add_right (g : ℕ) (u v₁ v₂ : Fin (2 * g) → ℤ) :
    heegaardSympForm g u (v₁ + v₂) = heegaardSympForm g u v₁ + heegaardSympForm g u v₂ := by
  simp only [heegaardSympForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left negation for `heegaardSympForm`. -/
@[simp, grind =] theorem heegaardSympForm_neg_left (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (-u) v = -heegaardSympForm g u v := by
  simp only [heegaardSympForm, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right negation for `heegaardSympForm`. -/
@[simp, grind =] theorem heegaardSympForm_neg_right (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g u (-v) = -heegaardSympForm g u v := by
  simp only [heegaardSympForm, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left scalar multiplication for `heegaardSympForm`. -/
@[grind =] theorem heegaardSympForm_smul_left (g : ℕ) (c : ℤ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (c • u) v = c * heegaardSympForm g u v := by
  simp only [heegaardSympForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right scalar multiplication for `heegaardSympForm`. -/
@[grind =] theorem heegaardSympForm_smul_right (g : ℕ) (c : ℤ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g u (c • v) = c * heegaardSympForm g u v := by
  simp only [heegaardSympForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The standard symplectic intersection form `heegaardSympForm g` bundled as an alternating
$\mathbb{Z}$-bilinear form on $\mathbb{Z}^{2g}$. -/
def heegaardSympBilin (g : ℕ) :
    LinearMap.BilinForm ℤ (Fin (2 * g) → ℤ) where
  toFun u :=
    { toFun := fun v ↦ heegaardSympForm g u v
      map_add' := heegaardSympForm_add_right g u
      map_smul' := fun c v ↦ by
        dsimp only [RingHom.id_apply]
        exact heegaardSympForm_smul_right g c u v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ heegaardSympForm_add_left g u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v ↦ heegaardSympForm_smul_left g c u v

@[simp, grind =] theorem heegaardSympBilin_apply (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympBilin g u v = heegaardSympForm g u v := by rfl

/-- `heegaardSympBilin g` is alternating. -/
theorem isAlt_heegaardSympBilin (g : ℕ) :
    LinearMap.BilinForm.IsAlt (heegaardSympBilin g) :=
  heegaardSympForm_self g

/-- Linear projection onto the left handlebody kernel $L_1 = \mathrm{span}(x_0, \dots, x_{g-1})$
(odd coordinates) in $\mathbb{Z}^{2g}$. -/
def leftHandlebodyProj (g : ℕ) : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) where
  toFun v j := if j.1 % 2 = 1 then v j else 0
  map_add' u v := by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Linear projection onto the right handlebody kernel $L_2 = \mathrm{span}(a_0, \dots, a_{g-1})$
(even coordinates) in $\mathbb{Z}^{2g}$. -/
def rightHandlebodyProj (g : ℕ) : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) where
  toFun v j := if j.1 % 2 = 0 then v j else 0
  map_add' u v := by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp, grind =] theorem leftHandlebodyProj_apply (g : ℕ) (v : Fin (2 * g) → ℤ)
    (j : Fin (2 * g)) :
    leftHandlebodyProj g v j = if j.1 % 2 = 1 then v j else 0 := by rfl

@[simp, grind =] theorem rightHandlebodyProj_apply (g : ℕ) (v : Fin (2 * g) → ℤ)
    (j : Fin (2 * g)) :
    rightHandlebodyProj g v j = if j.1 % 2 = 0 then v j else 0 := by rfl

@[grind =] theorem leftHandlebodyProj_apply_even (g : ℕ) (v : Fin (2 * g) → ℤ)
    (i : Fin g) :
    leftHandlebodyProj g v (evenIdx g i) = 0 := by
  simp only [leftHandlebodyProj_apply, evenIdx_val]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

@[grind =] theorem leftHandlebodyProj_apply_odd (g : ℕ) (v : Fin (2 * g) → ℤ)
    (i : Fin g) :
    leftHandlebodyProj g v (oddIdx g i) = v (oddIdx g i) := by
  simp only [leftHandlebodyProj_apply, oddIdx_val]
  exact ite_eq_left_iff.mpr fun h ↦ by omega

@[grind =] theorem rightHandlebodyProj_apply_even (g : ℕ) (v : Fin (2 * g) → ℤ)
    (i : Fin g) :
    rightHandlebodyProj g v (evenIdx g i) = v (evenIdx g i) := by
  simp only [rightHandlebodyProj_apply, evenIdx_val]
  exact ite_eq_left_iff.mpr fun h ↦ by omega

@[grind =] theorem rightHandlebodyProj_apply_odd (g : ℕ) (v : Fin (2 * g) → ℤ)
    (i : Fin g) :
    rightHandlebodyProj g v (oddIdx g i) = 0 := by
  simp only [rightHandlebodyProj_apply, oddIdx_val]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Direct-sum decomposition $p_1(v) + p_2(v) = v$ for the two handlebody kernel projections. -/
@[simp, grind =] theorem leftHandlebodyProj_add_rightHandlebodyProj (g : ℕ)
    (v : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g v + rightHandlebodyProj g v = v := by
  ext j
  simp only [Pi.add_apply, leftHandlebodyProj_apply, rightHandlebodyProj_apply]
  omega

/-- Direct-sum decomposition $p_2(v) + p_1(v) = v$ for the two handlebody kernel projections. -/
@[simp, grind =] theorem rightHandlebodyProj_add_leftHandlebodyProj (g : ℕ)
    (v : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g v + leftHandlebodyProj g v = v := by
  rw [add_comm, leftHandlebodyProj_add_rightHandlebodyProj]

@[simp, grind =] theorem leftHandlebodyProj_idem (g : ℕ) (v : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g (leftHandlebodyProj g v) = leftHandlebodyProj g v := by
  ext j; simp only [leftHandlebodyProj_apply]; split_ifs <;> rfl

@[simp, grind =] theorem rightHandlebodyProj_idem (g : ℕ) (v : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g (rightHandlebodyProj g v) = rightHandlebodyProj g v := by
  ext j; simp only [rightHandlebodyProj_apply]; split_ifs <;> rfl

@[simp, grind =] theorem leftHandlebodyProj_rightHandlebodyProj (g : ℕ) (v : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g (rightHandlebodyProj g v) = 0 := by
  ext j; simp only [leftHandlebodyProj_apply, rightHandlebodyProj_apply, Pi.zero_apply]
  split_ifs <;> omega

@[simp, grind =] theorem rightHandlebodyProj_leftHandlebodyProj (g : ℕ) (v : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g (leftHandlebodyProj g v) = 0 := by
  ext j; simp only [rightHandlebodyProj_apply, leftHandlebodyProj_apply, Pi.zero_apply]
  split_ifs <;> omega

/-- The left handlebody kernel $L_1$ is isotropic for `heegaardSympForm g`. -/
@[simp, grind =] theorem heegaardSympForm_leftHandlebodyProj (g : ℕ)
    (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (leftHandlebodyProj g u) (leftHandlebodyProj g v) = 0 := by
  simp [heegaardSympForm]

/-- The right handlebody kernel $L_2$ is isotropic for `heegaardSympForm g`. -/
@[simp, grind =] theorem heegaardSympForm_rightHandlebodyProj (g : ℕ)
    (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (rightHandlebodyProj g u) (rightHandlebodyProj g v) = 0 := by
  simp [heegaardSympForm]

/-- Any two vectors in $L_1 = \ker(i_{1*})$ have zero symplectic intersection pairing. -/
theorem heegaardSympForm_eq_zero_of_mem_left {g : ℕ} {u v : Fin (2 * g) → ℤ}
    (hu : leftHandlebodyProj g u = u) (hv : leftHandlebodyProj g v = v) :
    heegaardSympForm g u v = 0 := by
  rw [← hu, ← hv, heegaardSympForm_leftHandlebodyProj]

/-- Any two vectors in $L_2 = \ker(i_{2*})$ have zero symplectic intersection pairing. -/
theorem heegaardSympForm_eq_zero_of_mem_right {g : ℕ} {u v : Fin (2 * g) → ℤ}
    (hu : rightHandlebodyProj g u = u) (hv : rightHandlebodyProj g v = v) :
    heegaardSympForm g u v = 0 := by
  rw [← hu, ← hv, heegaardSympForm_rightHandlebodyProj]

/-- Lagrangian characterization of $L_1$: a class $u \in \mathbb{Z}^{2g}$ belongs to $L_1$
if and only if it pairs trivially with every class in $L_1$. -/
theorem leftHandlebodyProj_eq_self_iff_forall_sympForm_zero (g : ℕ) (u : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g u = u ↔
      ∀ w : Fin (2 * g) → ℤ, leftHandlebodyProj g w = w → heegaardSympForm g u w = 0 := by
  refine ⟨fun hu w hw ↦ heegaardSympForm_eq_zero_of_mem_left hu hw, fun h ↦ ?_⟩
  ext j
  have hj_lt := j.2
  by_cases hj : j.1 % 2 = 1
  · simp [hj]
  · simp only [leftHandlebodyProj_apply, hj, ↓reduceIte]
    let i : Fin g := ⟨j.1 / 2, by omega⟩
    let w : Fin (2 * g) → ℤ := fun k ↦ if k = oddIdx g i then 1 else 0
    have hw : leftHandlebodyProj g w = w := by
      ext k
      simp only [leftHandlebodyProj_apply, w]
      by_cases hk : k = oddIdx g i
      · subst hk; simp
      · simp [hk]
    have h0 := h w hw
    simp only [heegaardSympForm, w] at h0
    have hsum : ∑ m : Fin g, (u (evenIdx g m) *
        (if oddIdx g m = oddIdx g i then (1 : ℤ) else 0) -
        u (oddIdx g m) * (if evenIdx g m = oddIdx g i then (1 : ℤ) else 0)) =
        u (evenIdx g i) := by
      rw [Finset.sum_eq_single i]
      · have hne : evenIdx g i ≠ oddIdx g i := by
          intro heq; have := congrArg Fin.val heq; simp at this
        simp [hne]
      · intro m _ hmi
        have h1 : oddIdx g m ≠ oddIdx g i := by
          intro heq; apply hmi; ext; have := congrArg Fin.val heq; simp at this; omega
        have h2 : evenIdx g m ≠ oddIdx g i := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp [h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hj_eq : evenIdx g i = j := by ext; dsimp only [evenIdx, i]; omega
    rw [hsum, hj_eq] at h0
    exact h0.symm

/-- Lagrangian characterization of $L_2$: a class $u \in \mathbb{Z}^{2g}$ belongs to $L_2$
if and only if it pairs trivially with every class in $L_2$. -/
theorem rightHandlebodyProj_eq_self_iff_forall_sympForm_zero (g : ℕ) (u : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g u = u ↔
      ∀ w : Fin (2 * g) → ℤ, rightHandlebodyProj g w = w → heegaardSympForm g u w = 0 := by
  refine ⟨fun hu w hw ↦ heegaardSympForm_eq_zero_of_mem_right hu hw, fun h ↦ ?_⟩
  ext j
  have hj_lt := j.2
  by_cases hj : j.1 % 2 = 0
  · simp [hj]
  · simp only [rightHandlebodyProj_apply, hj, ↓reduceIte]
    let i : Fin g := ⟨j.1 / 2, by omega⟩
    let w : Fin (2 * g) → ℤ := fun k ↦ if k = evenIdx g i then 1 else 0
    have hw : rightHandlebodyProj g w = w := by
      ext k
      simp only [rightHandlebodyProj_apply, w]
      by_cases hk : k = evenIdx g i
      · subst hk; simp
      · simp [hk]
    have h0 := h w hw
    simp only [heegaardSympForm, w] at h0
    have hsum : ∑ m : Fin g, (u (evenIdx g m) *
        (if oddIdx g m = evenIdx g i then (1 : ℤ) else 0) -
        u (oddIdx g m) * (if evenIdx g m = evenIdx g i then (1 : ℤ) else 0)) =
        -u (oddIdx g i) := by
      rw [Finset.sum_eq_single i]
      · have hne : oddIdx g i ≠ evenIdx g i := by
          intro heq; have := congrArg Fin.val heq; simp at this
        simp [hne]
      · intro m _ hmi
        have h1 : oddIdx g m ≠ evenIdx g i := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        have h2 : evenIdx g m ≠ evenIdx g i := by
          intro heq; apply hmi; ext; have := congrArg Fin.val heq; simp at this; omega
        simp [h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hj_eq : oddIdx g i = j := by ext; dsimp only [oddIdx, i]; omega
    rw [hsum, hj_eq] at h0
    omega

/-! ### Intrinsic Algebraic Split Product and Genus-2 Bridge -/

/-- The intrinsic algebraic split product $\mathrm{split}(v) = \omega_g(p_2(v), p_1(v))$
associated to a genus-$g$ Heegaard splitting. -/
def splitProduct (g : ℕ) (v : Fin (2 * g) → ℤ) : ℤ :=
  heegaardSympForm g (rightHandlebodyProj g v) (leftHandlebodyProj g v)

/-- Definitional unfolding of `Heegaard.splitProduct`. -/
theorem splitProduct_def (g : ℕ) (v : Fin (2 * g) → ℤ) :
    splitProduct g v = heegaardSympForm g (rightHandlebodyProj g v) (leftHandlebodyProj g v) := by
  rfl

/-- Coordinate expansion $\mathrm{split}(v) = \sum_{i=0}^{g-1} v(2i) v(2i+1)$. -/
theorem splitProduct_eq_sum (g : ℕ) (v : Fin (2 * g) → ℤ) :
    splitProduct g v = ∑ i : Fin g, v (evenIdx g i) * v (oddIdx g i) := by
  simp only [splitProduct, heegaardSympForm, rightHandlebodyProj_apply_even,
    leftHandlebodyProj_apply_odd, rightHandlebodyProj_apply_odd, leftHandlebodyProj_apply_even,
    zero_mul, sub_zero]

@[grind =] theorem splitProduct_zero (g : ℕ) : splitProduct g 0 = 0 := by
  simp [splitProduct]

@[simp, grind =] theorem splitProduct_neg (g : ℕ) (v : Fin (2 * g) → ℤ) :
    splitProduct g (-v) = splitProduct g v := by
  simp [splitProduct]

@[grind =] theorem splitProduct_smul (g : ℕ) (c : ℤ) (v : Fin (2 * g) → ℤ) :
    splitProduct g (c • v) = c ^ 2 * splitProduct g v := by
  simp only [splitProduct, map_smul, heegaardSympForm_smul_left, heegaardSympForm_smul_right]
  ring

@[simp, grind =] theorem splitProduct_of_mem_left {g : ℕ} {v : Fin (2 * g) → ℤ}
    (hv : leftHandlebodyProj g v = v) :
    splitProduct g v = 0 := by
  have h0 : rightHandlebodyProj g v = 0 := by
    rw [← hv, rightHandlebodyProj_leftHandlebodyProj]
  simp [splitProduct, h0]

@[simp, grind =] theorem splitProduct_of_mem_right {g : ℕ} {v : Fin (2 * g) → ℤ}
    (hv : rightHandlebodyProj g v = v) :
    splitProduct g v = 0 := by
  have h0 : leftHandlebodyProj g v = 0 := by
    rw [← hv, leftHandlebodyProj_rightHandlebodyProj]
  simp [splitProduct, h0]

/-- Polarization identity for `splitProduct`. -/
theorem splitProduct_add (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    splitProduct g (u + v) = splitProduct g u + splitProduct g v +
      heegaardSympForm g (rightHandlebodyProj g u) (leftHandlebodyProj g v) +
      heegaardSympForm g (rightHandlebodyProj g v) (leftHandlebodyProj g u) := by
  simp only [splitProduct, map_add, heegaardSympForm_add_left, heegaardSympForm_add_right]
  ring

/-- The coordinate permutation `(a, x, b, y) ↦ (a, b, x, y)` on `Fin 4 → ℤ` bridging paired
Heegaard coordinates to block $(L_2, L_1)$ coordinates. -/
def finFourHeegaardEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun v := ![v 0, v 2, v 1, v 3]
  invFun v := ![v 0, v 2, v 1, v 3]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem finFourHeegaardEquiv_apply (v : Fin 4 → ℤ) :
    finFourHeegaardEquiv v = ![v 0, v 2, v 1, v 3] := by rfl

@[grind =] theorem finFourHeegaardEquiv_vec4 (a x b y : ℤ) :
    finFourHeegaardEquiv ![a, x, b, y] = ![a, b, x, y] := by rfl

@[simp, grind =] theorem finFourHeegaardEquiv_symm_eq :
    finFourHeegaardEquiv.symm = finFourHeegaardEquiv := by rfl

@[grind =] theorem finFourHeegaardEquiv_symm_apply (v : Fin 4 → ℤ) :
    finFourHeegaardEquiv.symm v = ![v 0, v 2, v 1, v 3] := by rfl

@[grind =] theorem finFourHeegaardEquiv_finFourHeegaardEquiv (v : Fin 4 → ℤ) :
    finFourHeegaardEquiv (finFourHeegaardEquiv v) = v :=
  finFourHeegaardEquiv.left_inv v

private lemma vec4_zero (a b c d : ℤ) : (![a, b, c, d] : Fin 4 → ℤ) 0 = a := rfl

private lemma vec4_one (a b c d : ℤ) : (![a, b, c, d] : Fin 4 → ℤ) 1 = b := rfl

private lemma vec4_two (a b c d : ℤ) : (![a, b, c, d] : Fin 4 → ℤ) 2 = c := rfl

private lemma vec4_three (a b c d : ℤ) : (![a, b, c, d] : Fin 4 → ℤ) 3 = d := rfl

/-- In genus $2$, `heegaardSympForm 2` agrees with
`PaperLib.Matrix.GeneralLinearGroup.symplecticFormVec` after applying `finFourHeegaardEquiv`. -/
@[simp, grind =] theorem heegaardSympForm_two_eq_symplecticFormVec (u v : Fin 4 → ℤ) :
    heegaardSympForm 2 u v =
      PaperLib.Matrix.GeneralLinearGroup.symplecticFormVec
        (finFourHeegaardEquiv u) (finFourHeegaardEquiv v) := by
  simp only [heegaardSympForm, Fin.sum_univ_two, evenIdx_two_zero, oddIdx_two_zero,
    evenIdx_two_one, oddIdx_two_one, PaperLib.Matrix.GeneralLinearGroup.symplecticFormVec_def,
    finFourHeegaardEquiv_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- In genus $2$, `splitProduct 2` agrees with
`PaperLib.Matrix.GeneralLinearGroup.splitProductVec` after applying `finFourHeegaardEquiv`. -/
@[simp, grind =] theorem splitProduct_two_eq_splitProductVec (v : Fin 4 → ℤ) :
    splitProduct 2 v =
      PaperLib.Matrix.GeneralLinearGroup.splitProductVec (finFourHeegaardEquiv v) := by
  simp only [splitProduct_eq_sum, Fin.sum_univ_two, evenIdx_two_zero, oddIdx_two_zero,
    evenIdx_two_one, oddIdx_two_one, PaperLib.Matrix.GeneralLinearGroup.splitProductVec_def,
    finFourHeegaardEquiv_apply, vec4_zero, vec4_one, vec4_two, vec4_three]

/-! ### Seifert and Surface-Linking Bilinear Forms -/

/-- The canonical asymmetric bilinear form $\beta(u, v) = \omega_g(p_2(u), p_1(v))$ whose
diagonal is `splitProduct g`. -/
def splitBilin (g : ℕ) : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ where
  toFun u := (heegaardSympBilin g (rightHandlebodyProj g u)).comp (leftHandlebodyProj g)
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      heegaardSympBilin_apply, map_smul]

@[simp, grind =] theorem splitBilin_apply (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    splitBilin g u v = heegaardSympForm g (rightHandlebodyProj g u) (leftHandlebodyProj g v) := by
  rfl

@[grind =] theorem splitBilin_self (g : ℕ) (v : Fin (2 * g) → ℤ) :
    splitBilin g v v = splitProduct g v := by rfl

theorem splitBilin_sub_swap (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    splitBilin g u v - splitBilin g v u = heegaardSympForm g u v := by
  have hu : u = leftHandlebodyProj g u + rightHandlebodyProj g u :=
    (leftHandlebodyProj_add_rightHandlebodyProj g u).symm
  have hv : v = leftHandlebodyProj g v + rightHandlebodyProj g v :=
    (leftHandlebodyProj_add_rightHandlebodyProj g v).symm
  conv_rhs => rw [hu, hv]
  simp only [heegaardSympForm_add_left, heegaardSympForm_add_right,
    heegaardSympForm_leftHandlebodyProj, heegaardSympForm_rightHandlebodyProj,
    splitBilin_apply, zero_add, add_zero]
  rw [heegaardSympForm_skew g (leftHandlebodyProj g u) (rightHandlebodyProj g v)]
  ring

theorem splitBilin_eq_zero_of_mem_left {g : ℕ} {u v : Fin (2 * g) → ℤ}
    (hu : leftHandlebodyProj g u = u) :
    splitBilin g u v = 0 := by
  have h0 : rightHandlebodyProj g u = 0 := by
    rw [← hu, rightHandlebodyProj_leftHandlebodyProj]
  simp [splitBilin_apply, h0]

theorem splitBilin_eq_zero_of_mem_right {g : ℕ} {u v : Fin (2 * g) → ℤ}
    (hv : rightHandlebodyProj g v = v) :
    splitBilin g u v = 0 := by
  have h0 : leftHandlebodyProj g v = 0 := by
    rw [← hv, leftHandlebodyProj_rightHandlebodyProj]
  simp [splitBilin_apply, h0]

/-- Uniqueness of a Seifert / surface-linking bilinear form: any bilinear form $\lambda$
satisfying $\lambda(u, v) - \lambda(v, u) = \omega_g(u, v)$ and vanishing on $L_1 \times \_$
and $\_ \times L_2$ coincides identically with `splitBilin g`. -/
theorem splitBilin_eq_of_seifertForm {g : ℕ}
    (lam : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ)
    (hskew : ∀ u v, lam u v - lam v u = heegaardSympForm g u v)
    (hleft : ∀ u v, leftHandlebodyProj g u = u → lam u v = 0)
    (hright : ∀ u v, rightHandlebodyProj g v = v → lam u v = 0)
    (u v : Fin (2 * g) → ℤ) :
    lam u v = splitBilin g u v := by
  have hu : u = leftHandlebodyProj g u + rightHandlebodyProj g u :=
    (leftHandlebodyProj_add_rightHandlebodyProj g u).symm
  have hv : v = leftHandlebodyProj g v + rightHandlebodyProj g v :=
    (leftHandlebodyProj_add_rightHandlebodyProj g v).symm
  have h1 : lam (leftHandlebodyProj g u) (leftHandlebodyProj g v) = 0 :=
    hleft _ _ (leftHandlebodyProj_idem g u)
  have h2 : lam (leftHandlebodyProj g u) (rightHandlebodyProj g v) = 0 :=
    hleft _ _ (leftHandlebodyProj_idem g u)
  have h3 : lam (rightHandlebodyProj g u) (rightHandlebodyProj g v) = 0 :=
    hright _ _ (rightHandlebodyProj_idem g v)
  have h4 : lam (leftHandlebodyProj g v) (rightHandlebodyProj g u) = 0 :=
    hleft _ _ (leftHandlebodyProj_idem g v)
  have h5 := hskew (rightHandlebodyProj g u) (leftHandlebodyProj g v)
  rw [h4, sub_zero] at h5
  calc
    lam u v = lam (leftHandlebodyProj g u + rightHandlebodyProj g u)
        (leftHandlebodyProj g v + rightHandlebodyProj g v) := by
          conv_lhs => rw [hu, hv]
    _ = lam (leftHandlebodyProj g u) (leftHandlebodyProj g v) +
        lam (leftHandlebodyProj g u) (rightHandlebodyProj g v) +
        lam (rightHandlebodyProj g u) (leftHandlebodyProj g v) +
        lam (rightHandlebodyProj g u) (rightHandlebodyProj g v) := by
          simp only [map_add, LinearMap.add_apply]; ring
    _ = splitBilin g u v := by
          rw [h1, h2, h3, h5]; simp [splitBilin_apply]

/-- Any Seifert / surface-linking bilinear form $\lambda$ satisfying
$\lambda(u, v) - \lambda(v, u) = \omega_g(u, v)$ and vanishing on $L_1 \times \_$ and
$\_ \times L_2$ has diagonal $\lambda(v, v) = \mathrm{splitProduct}\ g\ v$. -/
theorem splitProduct_eq_of_seifertForm {g : ℕ}
    (lam : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ)
    (hskew : ∀ u v, lam u v - lam v u = heegaardSympForm g u v)
    (hleft : ∀ u v, leftHandlebodyProj g u = u → lam u v = 0)
    (hright : ∀ u v, rightHandlebodyProj g v = v → lam u v = 0)
    (v : Fin (2 * g) → ℤ) :
    lam v v = splitProduct g v :=
  splitBilin_eq_of_seifertForm lam hskew hleft hright v v

/-- Dual-orientation surface-linking form theorem: any bilinear form $\lambda$ satisfying
$\lambda(u, v) - \lambda(v, u) = -\omega_g(u, v)$ and vanishing on $L_2 \times \_$ and
$\_ \times L_1$ also has diagonal $\lambda(v, v) = \mathrm{splitProduct}\ g\ v$. -/
theorem splitProduct_eq_of_seifertForm_dual {g : ℕ}
    (lam : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ)
    (hskew : ∀ u v, lam u v - lam v u = -heegaardSympForm g u v)
    (hright : ∀ u v, rightHandlebodyProj g u = u → lam u v = 0)
    (hleft : ∀ u v, leftHandlebodyProj g v = v → lam u v = 0)
    (v : Fin (2 * g) → ℤ) :
    lam v v = splitProduct g v := by
  have hv : v = leftHandlebodyProj g v + rightHandlebodyProj g v :=
    (leftHandlebodyProj_add_rightHandlebodyProj g v).symm
  have h1 : lam (leftHandlebodyProj g v) (leftHandlebodyProj g v) = 0 :=
    hleft _ _ (leftHandlebodyProj_idem g v)
  have h2 : lam (rightHandlebodyProj g v) (leftHandlebodyProj g v) = 0 :=
    hright _ _ (rightHandlebodyProj_idem g v)
  have h3 : lam (rightHandlebodyProj g v) (rightHandlebodyProj g v) = 0 :=
    hright _ _ (rightHandlebodyProj_idem g v)
  have h4 := hskew (leftHandlebodyProj g v) (rightHandlebodyProj g v)
  rw [h2, sub_zero, heegaardSympForm_skew] at h4
  calc
    lam v v = lam (leftHandlebodyProj g v + rightHandlebodyProj g v)
        (leftHandlebodyProj g v + rightHandlebodyProj g v) := by
          conv_lhs => rw [hv]
    _ = lam (leftHandlebodyProj g v) (leftHandlebodyProj g v) +
        lam (leftHandlebodyProj g v) (rightHandlebodyProj g v) +
        lam (rightHandlebodyProj g v) (leftHandlebodyProj g v) +
        lam (rightHandlebodyProj g v) (rightHandlebodyProj g v) := by
          simp only [map_add, LinearMap.add_apply]; ring
    _ = splitProduct g v := by
          rw [h1, h2, h3, h4]; simp [splitProduct]

/-! ### Goeritz Block Automorphisms, Handlebody Swap, and Symplectic Transvections -/

private def blockSum {g : ℕ} (A B : Matrix (Fin g) (Fin g) ℤ) :
    Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr i, Sum.inr j => B i j
  | _, _ => 0

private def heegaardBlockMat (g : ℕ) (A B : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  Matrix.of fun r c ↦ blockSum A B ((parityEquiv g).symm r) ((parityEquiv g).symm c)

private lemma heegaardBlockMat_one (g : ℕ) : heegaardBlockMat g 1 1 = 1 := by
  ext r c
  simp only [heegaardBlockMat, Matrix.of_apply, Matrix.one_apply]
  have hrc : (parityEquiv g).symm r = (parityEquiv g).symm c ↔ r = c :=
    (parityEquiv g).symm.injective.eq_iff
  rcases h1 : (parityEquiv g).symm r with i | i <;>
    rcases h2 : (parityEquiv g).symm c with j | j
  · have hij : i = j ↔ r = c := by rw [← hrc, h1, h2, Sum.inl.injEq]
    simp [blockSum, Matrix.one_apply, hij]
  · have hne : r ≠ c := fun h ↦ by subst h; simp [h1] at h2
    simp [blockSum, hne]
  · have hne : r ≠ c := fun h ↦ by subst h; simp [h1] at h2
    simp [blockSum, hne]
  · have hij : i = j ↔ r = c := by rw [← hrc, h1, h2, Sum.inr.injEq]
    simp [blockSum, Matrix.one_apply, hij]

private lemma heegaardBlockMat_mul (g : ℕ) (A₁ A₂ B₁ B₂ : Matrix (Fin g) (Fin g) ℤ) :
    heegaardBlockMat g (A₁ * A₂) (B₁ * B₂) =
      heegaardBlockMat g A₁ B₁ * heegaardBlockMat g A₂ B₂ := by
  ext r c
  rw [Matrix.mul_apply, ← Fintype.sum_equiv (parityEquiv g) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have hL : ∀ x : Fin g, parityEquiv g (Sum.inl x) = evenIdx g x := fun _ ↦ rfl
  have hR : ∀ x : Fin g, parityEquiv g (Sum.inr x) = oddIdx g x := fun _ ↦ rfl
  simp only [heegaardBlockMat, Matrix.of_apply, hL, hR,
    parityEquiv_symm_even, parityEquiv_symm_odd]
  rcases (parityEquiv g).symm r with i | i <;>
    rcases (parityEquiv g).symm c with j | j <;>
    simp [blockSum, Matrix.mul_apply]

private def heegaardBlockGLFun (g : ℕ) (A : GL (Fin g) ℤ) : GL (Fin (2 * g)) ℤ :=
  ⟨heegaardBlockMat g A.val ((A⁻¹).val)ᵀ, heegaardBlockMat g (A⁻¹).val (A.val)ᵀ,
    by rw [← heegaardBlockMat_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      heegaardBlockMat_one],
    by rw [← heegaardBlockMat_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
      heegaardBlockMat_one]⟩

/-- The canonical embedding $\mathrm{GL}_g(\mathbb{Z}) \hookrightarrow \mathrm{GL}_{2g}(\mathbb{Z})$
acting by $A$ on $L_2$ and $(A^{\mathsf{T}})^{-1}$ on $L_1$. -/
def heegaardBlockGL (g : ℕ) : GL (Fin g) ℤ →* GL (Fin (2 * g)) ℤ where
  toFun := heegaardBlockGLFun g
  map_one' := Units.ext <| by
    change heegaardBlockMat g (1 : GL (Fin g) ℤ).val (((1 : GL (Fin g) ℤ)⁻¹).val)ᵀ = 1
    simp [heegaardBlockMat_one]
  map_mul' A₁ A₂ := by
    apply Units.ext
    have hinv : (A₁ * A₂)⁻¹ = A₂⁻¹ * A₁⁻¹ := by group
    change heegaardBlockMat g (A₁ * A₂).val (((A₁ * A₂)⁻¹).val)ᵀ = _
    rw [hinv, Units.val_mul, Units.val_mul, Matrix.transpose_mul, heegaardBlockMat_mul]
    rfl

@[simp, grind =] theorem heegaardBlockGL_mulVec_even (g : ℕ) (A : GL (Fin g) ℤ)
    (v : Fin (2 * g) → ℤ) (i : Fin g) :
    ((heegaardBlockGL g A).val *ᵥ v) (evenIdx g i) =
      ∑ j : Fin g, A.val i j * v (evenIdx g j) := by
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (parityEquiv g) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have hL : ∀ x : Fin g, parityEquiv g (Sum.inl x) = evenIdx g x := fun _ ↦ rfl
  have hR : ∀ x : Fin g, parityEquiv g (Sum.inr x) = oddIdx g x := fun _ ↦ rfl
  simp [heegaardBlockGL, heegaardBlockGLFun, heegaardBlockMat, hL, hR,
    parityEquiv_symm_even, parityEquiv_symm_odd, blockSum]

@[simp, grind =] theorem heegaardBlockGL_mulVec_odd (g : ℕ) (A : GL (Fin g) ℤ)
    (v : Fin (2 * g) → ℤ) (i : Fin g) :
    ((heegaardBlockGL g A).val *ᵥ v) (oddIdx g i) =
      ∑ j : Fin g, (A⁻¹).val j i * v (oddIdx g j) := by
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (parityEquiv g) _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have hL : ∀ x : Fin g, parityEquiv g (Sum.inl x) = evenIdx g x := fun _ ↦ rfl
  have hR : ∀ x : Fin g, parityEquiv g (Sum.inr x) = oddIdx g x := fun _ ↦ rfl
  simp [heegaardBlockGL, heegaardBlockGLFun, heegaardBlockMat, hL, hR,
    parityEquiv_symm_even, parityEquiv_symm_odd, blockSum]

/-- `heegaardBlockGL g A` commutes with `leftHandlebodyProj g`. -/
@[simp, grind =] theorem leftHandlebodyProj_heegaardBlockGL (g : ℕ) (A : GL (Fin g) ℤ)
    (v : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g ((heegaardBlockGL g A).val *ᵥ v) =
      (heegaardBlockGL g A).val *ᵥ leftHandlebodyProj g v := by
  ext k
  have hk_lt := k.2
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  by_cases hk : k.1 % 2 = 0
  · have hkeq : k = evenIdx g i := by ext; dsimp only [evenIdx, i]; omega
    rw [hkeq, leftHandlebodyProj_apply_even, heegaardBlockGL_mulVec_even]
    simp
  · have hkeq : k = oddIdx g i := by ext; dsimp only [oddIdx, i]; omega
    rw [hkeq, leftHandlebodyProj_apply_odd, heegaardBlockGL_mulVec_odd,
      heegaardBlockGL_mulVec_odd]
    simp

/-- `heegaardBlockGL g A` commutes with `rightHandlebodyProj g`. -/
@[simp, grind =] theorem rightHandlebodyProj_heegaardBlockGL (g : ℕ) (A : GL (Fin g) ℤ)
    (v : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g ((heegaardBlockGL g A).val *ᵥ v) =
      (heegaardBlockGL g A).val *ᵥ rightHandlebodyProj g v := by
  ext k
  have hk_lt := k.2
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  by_cases hk : k.1 % 2 = 0
  · have hkeq : k = evenIdx g i := by ext; dsimp only [evenIdx, i]; omega
    rw [hkeq, rightHandlebodyProj_apply_even, heegaardBlockGL_mulVec_even,
      heegaardBlockGL_mulVec_even]
    simp
  · have hkeq : k = oddIdx g i := by ext; dsimp only [oddIdx, i]; omega
    rw [hkeq, rightHandlebodyProj_apply_odd, heegaardBlockGL_mulVec_odd]
    simp

private lemma top_dot_bot_heegaardBlockGL (g : ℕ) (A : GL (Fin g) ℤ)
    (u v : Fin (2 * g) → ℤ) :
    ∑ i : Fin g, ((heegaardBlockGL g A).val *ᵥ u) (evenIdx g i) *
      ((heegaardBlockGL g A).val *ᵥ v) (oddIdx g i) =
    ∑ i : Fin g, u (evenIdx g i) * v (oddIdx g i) := by
  simp only [heegaardBlockGL_mulVec_even, heegaardBlockGL_mulVec_odd]
  have hinvA : (A⁻¹).val * A.val = 1 := Units.inv_mul A
  calc
    ∑ i : Fin g, (∑ j : Fin g, A.val i j * u (evenIdx g j)) *
        (∑ k : Fin g, (A⁻¹).val k i * v (oddIdx g k))
      = ∑ i : Fin g, ∑ j : Fin g, ∑ k : Fin g,
          ((A⁻¹).val k i * A.val i j) * (u (evenIdx g j) * v (oddIdx g k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin g, ∑ k : Fin g,
          (∑ i : Fin g, (A⁻¹).val k i * A.val i j) *
            (u (evenIdx g j) * v (oddIdx g k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin g, ∑ k : Fin g,
          (1 : Matrix (Fin g) (Fin g) ℤ) k j *
            (u (evenIdx g j) * v (oddIdx g k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mul_apply, hinvA]
    _ = ∑ j : Fin g, u (evenIdx g j) * v (oddIdx g j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.one_apply]

/-- Every Goeritz block automorphism preserves `heegaardSympForm g`. -/
@[simp, grind =] theorem heegaardSympForm_heegaardBlockGL (g : ℕ) (A : GL (Fin g) ℤ)
    (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g ((heegaardBlockGL g A).val *ᵥ u) ((heegaardBlockGL g A).val *ᵥ v) =
      heegaardSympForm g u v := by
  have h1 := top_dot_bot_heegaardBlockGL g A u v
  have h2 : ∑ i : Fin g, ((heegaardBlockGL g A).val *ᵥ u) (oddIdx g i) *
      ((heegaardBlockGL g A).val *ᵥ v) (evenIdx g i) =
      ∑ i : Fin g, u (oddIdx g i) * v (evenIdx g i) := by
    simpa only [mul_comm] using top_dot_bot_heegaardBlockGL g A v u
  simp only [heegaardSympForm, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) h1 h2

/-- Every Goeritz block automorphism preserves `splitProduct g`. -/
@[simp, grind =] theorem splitProduct_heegaardBlockGL (g : ℕ) (A : GL (Fin g) ℤ)
    (v : Fin (2 * g) → ℤ) :
    splitProduct g ((heegaardBlockGL g A).val *ᵥ v) = splitProduct g v := by
  rw [splitProduct_eq_sum, splitProduct_eq_sum]
  exact top_dot_bot_heegaardBlockGL g A v v

/-- In genus $2$, `heegaardBlockGL 2 A` intertwines with
`PaperLib.Matrix.GeneralLinearGroup.goeritzBlock A` via `finFourHeegaardEquiv`. -/
@[grind =] theorem finFourHeegaardEquiv_heegaardBlockGL_two (A : GL (Fin 2) ℤ)
    (v : Fin 4 → ℤ) :
    finFourHeegaardEquiv ((heegaardBlockGL 2 A).val *ᵥ v) =
      (PaperLib.Matrix.GeneralLinearGroup.goeritzBlock A).val *ᵥ finFourHeegaardEquiv v := by
  ext i
  fin_cases i
  · have h0 := heegaardBlockGL_mulVec_even 2 A v 0
    simp only [evenIdx_two_zero, evenIdx_two_one, Fin.sum_univ_two] at h0
    simp only [finFourHeegaardEquiv_apply, Fin.zero_eta, Fin.isValue, vec4_zero,
      PaperLib.Matrix.GeneralLinearGroup.goeritzBlock_mulVec_zero, vec4_one]
    exact h0
  · have h1 := heegaardBlockGL_mulVec_even 2 A v 1
    simp only [evenIdx_two_zero, evenIdx_two_one, Fin.sum_univ_two] at h1
    simp only [finFourHeegaardEquiv_apply, Fin.mk_one, Fin.isValue, vec4_one,
      PaperLib.Matrix.GeneralLinearGroup.goeritzBlock_mulVec_one, vec4_zero]
    exact h1
  · have h2 := heegaardBlockGL_mulVec_odd 2 A v 0
    simp only [oddIdx_two_zero, oddIdx_two_one, Fin.sum_univ_two] at h2
    simp only [finFourHeegaardEquiv_apply, Fin.reduceFinMk, Fin.isValue, vec4_two,
      PaperLib.Matrix.GeneralLinearGroup.goeritzBlock_mulVec_two, vec4_three]
    exact h2
  · have h3 := heegaardBlockGL_mulVec_odd 2 A v 1
    simp only [oddIdx_two_zero, oddIdx_two_one, Fin.sum_univ_two] at h3
    simp only [finFourHeegaardEquiv_apply, Fin.reduceFinMk, Fin.isValue, vec4_three,
      PaperLib.Matrix.GeneralLinearGroup.goeritzBlock_mulVec_three, vec4_two]
    exact h3

private def swapIndex (g : ℕ) (k : Fin (2 * g)) : Fin (2 * g) :=
  have hk := k.2
  if h : k.1 % 2 = 0 then ⟨k.1 + 1, by omega⟩ else ⟨k.1 - 1, by omega⟩

private lemma swapIndex_swapIndex (g : ℕ) (k : Fin (2 * g)) :
    swapIndex g (swapIndex g k) = k := by
  have hk := k.2
  by_cases h : k.1 % 2 = 0
  · have hs : swapIndex g k = ⟨k.1 + 1, by omega⟩ := dite_eq_left h
    rw [hs]
    have h' : (k.1 + 1) % 2 ≠ 0 := by omega
    rw [swapIndex, dite_eq_right h']
    ext; dsimp only; omega
  · have hs : swapIndex g k = ⟨k.1 - 1, by omega⟩ := dite_eq_right h
    rw [hs]
    have h' : (k.1 - 1) % 2 = 0 := by omega
    rw [swapIndex, dite_eq_left h']
    ext; dsimp only; omega

private lemma swapIndex_eq_iff (g : ℕ) (r c : Fin (2 * g)) :
    c = swapIndex g r ↔ r = swapIndex g c := by
  constructor
  · intro h; rw [h, swapIndex_swapIndex]
  · intro h; rw [h, swapIndex_swapIndex]

private lemma swapIndex_inj (g : ℕ) (r c : Fin (2 * g)) :
    swapIndex g r = swapIndex g c ↔ r = c := by
  constructor
  · intro h; rw [← swapIndex_swapIndex g r, ← swapIndex_swapIndex g c, h]
  · intro h; rw [h]

private def heegaardSwapMat (g : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  Matrix.of fun r c ↦ if c = swapIndex g r then 1 else 0

private lemma heegaardSwapMat_mul_self (g : ℕ) :
    heegaardSwapMat g * heegaardSwapMat g = 1 := by
  ext r c
  simp only [heegaardSwapMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapIndex g r)]
  · simp [swapIndex_eq_iff, swapIndex_inj]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The involution in $\mathrm{GL}_{2g}(\mathbb{Z})$ exchanging the two handlebody lagrangians
$L_2 \leftrightarrow L_1$ via $(a_i, x_i) \mapsto (x_i, a_i)$. -/
def heegaardSwapGL (g : ℕ) : GL (Fin (2 * g)) ℤ :=
  ⟨heegaardSwapMat g, heegaardSwapMat g,
    heegaardSwapMat_mul_self g, heegaardSwapMat_mul_self g⟩

@[simp, grind =] theorem heegaardSwapGL_mul_self (g : ℕ) :
    heegaardSwapGL g * heegaardSwapGL g = 1 :=
  Units.ext (heegaardSwapMat_mul_self g)

@[simp, grind =] theorem heegaardSwapGL_sq (g : ℕ) :
    heegaardSwapGL g ^ 2 = 1 := by
  rw [sq, heegaardSwapGL_mul_self]

@[simp, grind =] theorem heegaardSwapGL_inv (g : ℕ) :
    (heegaardSwapGL g)⁻¹ = heegaardSwapGL g :=
  inv_eq_of_mul_eq_one_right (heegaardSwapGL_mul_self g)

@[simp, grind =] theorem heegaardSwapGL_mulVec_even (g : ℕ) (v : Fin (2 * g) → ℤ) (i : Fin g) :
    ((heegaardSwapGL g).val *ᵥ v) (evenIdx g i) = v (oddIdx g i) := by
  simp only [heegaardSwapGL, heegaardSwapMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hmod : (evenIdx g i).1 % 2 = 0 := by simp [evenIdx]
  have hswap : swapIndex g (evenIdx g i) = oddIdx g i := by
    rw [swapIndex, dite_eq_left hmod]
    ext; rfl
  rw [Finset.sum_eq_single (oddIdx g i)]
  · simp [hswap]
  · intro k _ hk; simp [hswap, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =] theorem heegaardSwapGL_mulVec_odd (g : ℕ) (v : Fin (2 * g) → ℤ) (i : Fin g) :
    ((heegaardSwapGL g).val *ᵥ v) (oddIdx g i) = v (evenIdx g i) := by
  simp only [heegaardSwapGL, heegaardSwapMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hmod : (oddIdx g i).1 % 2 ≠ 0 := by simp [oddIdx]
  have hswap : swapIndex g (oddIdx g i) = evenIdx g i := by
    rw [swapIndex, dite_eq_right hmod]
    ext; simp [oddIdx, evenIdx]
  rw [Finset.sum_eq_single (evenIdx g i)]
  · simp [hswap]
  · intro k _ hk; simp [hswap, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =] theorem leftHandlebodyProj_heegaardSwapGL (g : ℕ) (v : Fin (2 * g) → ℤ) :
    leftHandlebodyProj g ((heegaardSwapGL g).val *ᵥ v) =
      (heegaardSwapGL g).val *ᵥ rightHandlebodyProj g v := by
  ext k
  have hk_lt := k.2
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  by_cases hk : k.1 % 2 = 0
  · have hkeq : k = evenIdx g i := by ext; dsimp only [evenIdx, i]; omega
    rw [hkeq, leftHandlebodyProj_apply_even, heegaardSwapGL_mulVec_even,
      rightHandlebodyProj_apply_odd]
  · have hkeq : k = oddIdx g i := by ext; dsimp only [oddIdx, i]; omega
    rw [hkeq, leftHandlebodyProj_apply_odd, heegaardSwapGL_mulVec_odd,
      heegaardSwapGL_mulVec_odd, rightHandlebodyProj_apply_even]

@[simp, grind =] theorem rightHandlebodyProj_heegaardSwapGL (g : ℕ) (v : Fin (2 * g) → ℤ) :
    rightHandlebodyProj g ((heegaardSwapGL g).val *ᵥ v) =
      (heegaardSwapGL g).val *ᵥ leftHandlebodyProj g v := by
  ext k
  have hk_lt := k.2
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  by_cases hk : k.1 % 2 = 0
  · have hkeq : k = evenIdx g i := by ext; dsimp only [evenIdx, i]; omega
    rw [hkeq, rightHandlebodyProj_apply_even, heegaardSwapGL_mulVec_even,
      heegaardSwapGL_mulVec_even, leftHandlebodyProj_apply_odd]
  · have hkeq : k = oddIdx g i := by ext; dsimp only [oddIdx, i]; omega
    rw [hkeq, rightHandlebodyProj_apply_odd, heegaardSwapGL_mulVec_odd,
      leftHandlebodyProj_apply_even]

/-- Exchanging the two handlebodies reverses the sign of the symplectic form
`heegaardSympForm g`. -/
@[simp, grind =] theorem heegaardSympForm_heegaardSwapGL (g : ℕ) (u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g ((heegaardSwapGL g).val *ᵥ u) ((heegaardSwapGL g).val *ᵥ v) =
      -heegaardSympForm g u v := by
  simp only [heegaardSympForm, heegaardSwapGL_mulVec_even, heegaardSwapGL_mulVec_odd,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exchanging the two handlebodies preserves `splitProduct g`. -/
@[simp, grind =] theorem splitProduct_heegaardSwapGL (g : ℕ) (v : Fin (2 * g) → ℤ) :
    splitProduct g ((heegaardSwapGL g).val *ᵥ v) = splitProduct g v := by
  simp only [splitProduct_eq_sum, heegaardSwapGL_mulVec_even, heegaardSwapGL_mulVec_odd]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The symplectic transvection $v \mapsto v + \omega_g(v, c) c$ along a homology class
$c \in \mathbb{Z}^{2g}$ (the homological action of a positive Dehn twist about $c$). -/
def sympTransvection (g : ℕ) (c v : Fin (2 * g) → ℤ) : Fin (2 * g) → ℤ :=
  v + heegaardSympForm g v c • c

/-- Definitional unfolding of `Heegaard.sympTransvection`. -/
theorem sympTransvection_def (g : ℕ) (c v : Fin (2 * g) → ℤ) :
    sympTransvection g c v = v + heegaardSympForm g v c • c := by rfl

/-- Identification of `sympTransvection g c` with the general bilinear symplectic transvection
`LinearMap.BilinForm.IsAlt.symplecticTransvection (isAlt_heegaardSympBilin g) c (-1)`. -/
theorem sympTransvection_eq_bilinear_symplecticTransvection (g : ℕ)
    (c v : Fin (2 * g) → ℤ) :
    sympTransvection g c v =
      LinearMap.BilinForm.IsAlt.symplecticTransvection (isAlt_heegaardSympBilin g) c (-1) v := by
  rw [LinearMap.BilinForm.symplecticTransvection_apply, sympTransvection_def,
    heegaardSympBilin_apply, heegaardSympForm_skew g c v]
  simp

@[simp, grind =] theorem sympTransvection_zero_left (g : ℕ) (v : Fin (2 * g) → ℤ) :
    sympTransvection g 0 v = v := by
  simp [sympTransvection]

@[simp, grind =] theorem sympTransvection_self (g : ℕ) (c : Fin (2 * g) → ℤ) :
    sympTransvection g c c = c := by
  simp [sympTransvection]

@[simp, grind =] theorem sympTransvection_neg_left (g : ℕ) (c v : Fin (2 * g) → ℤ) :
    sympTransvection g (-c) v = sympTransvection g c v := by
  simp [sympTransvection]

@[grind =] theorem sympTransvection_sub_self (g : ℕ) (c v : Fin (2 * g) → ℤ) :
    sympTransvection g c v - heegaardSympForm g (sympTransvection g c v) c • c = v := by
  simp only [sympTransvection, heegaardSympForm_add_left, heegaardSympForm_smul_left,
    heegaardSympForm_self, mul_zero, add_zero]
  module

/-- Every symplectic transvection preserves `heegaardSympForm g`. -/
@[simp, grind =] theorem heegaardSympForm_sympTransvection (g : ℕ)
    (c u v : Fin (2 * g) → ℤ) :
    heegaardSympForm g (sympTransvection g c u) (sympTransvection g c v) =
      heegaardSympForm g u v := by
  simp only [sympTransvection_def, heegaardSympForm_add_left, heegaardSympForm_add_right,
    heegaardSympForm_smul_left, heegaardSympForm_smul_right, heegaardSympForm_self,
    mul_zero, add_zero]
  rw [heegaardSympForm_skew g c v]
  ring

/-- General transformation formula for `splitProduct g` under a symplectic transvection
$v \mapsto v + \omega_g(v, c) c$. -/
theorem splitProduct_sympTransvection (g : ℕ) (c v : Fin (2 * g) → ℤ) :
    splitProduct g (sympTransvection g c v) =
      splitProduct g v + heegaardSympForm g v c ^ 2 * splitProduct g c +
        heegaardSympForm g v c *
          (heegaardSympForm g (rightHandlebodyProj g v) (leftHandlebodyProj g c) +
            heegaardSympForm g (rightHandlebodyProj g c) (leftHandlebodyProj g v)) := by
  rw [sympTransvection_def, splitProduct_add, splitProduct_smul]
  simp only [map_smul, heegaardSympForm_smul_left, heegaardSympForm_smul_right]
  ring

/-- Transformation of `splitProduct g` under a symplectic transvection along $c \in L_1$:
$$\mathrm{split}(v + \omega_g(v, c) c) = \mathrm{split}(v) + \omega_g(v, c)^2.$$ -/
theorem splitProduct_sympTransvection_of_mem_left {g : ℕ} {c : Fin (2 * g) → ℤ}
    (hc : leftHandlebodyProj g c = c) (v : Fin (2 * g) → ℤ) :
    splitProduct g (sympTransvection g c v) =
      splitProduct g v + heegaardSympForm g v c ^ 2 := by
  have hrc : rightHandlebodyProj g c = 0 := by
    rw [← hc, rightHandlebodyProj_leftHandlebodyProj]
  have hvc : heegaardSympForm g (rightHandlebodyProj g v) c = heegaardSympForm g v c := by
    have hv : v = leftHandlebodyProj g v + rightHandlebodyProj g v :=
      (leftHandlebodyProj_add_rightHandlebodyProj g v).symm
    conv_rhs => rw [hv]
    rw [heegaardSympForm_add_left, heegaardSympForm_eq_zero_of_mem_left
      (leftHandlebodyProj_idem g v) hc, zero_add]
  rw [splitProduct_sympTransvection, splitProduct_of_mem_left hc, hrc, hc, hvc]
  simp only [heegaardSympForm_zero_left, mul_zero, add_zero]
  ring

/-- Transformation of `splitProduct g` under a symplectic transvection along $c \in L_2$:
$$\mathrm{split}(v + \omega_g(v, c) c) = \mathrm{split}(v) - \omega_g(v, c)^2.$$ -/
theorem splitProduct_sympTransvection_of_mem_right {g : ℕ} {c : Fin (2 * g) → ℤ}
    (hc : rightHandlebodyProj g c = c) (v : Fin (2 * g) → ℤ) :
    splitProduct g (sympTransvection g c v) =
      splitProduct g v - heegaardSympForm g v c ^ 2 := by
  have hlc : leftHandlebodyProj g c = 0 := by
    rw [← hc, leftHandlebodyProj_rightHandlebodyProj]
  have hcv : heegaardSympForm g c (leftHandlebodyProj g v) = -heegaardSympForm g v c := by
    have hv : v = leftHandlebodyProj g v + rightHandlebodyProj g v :=
      (leftHandlebodyProj_add_rightHandlebodyProj g v).symm
    rw [heegaardSympForm_skew g c (leftHandlebodyProj g v)]
    congr 1
    conv_rhs => rw [hv]
    rw [heegaardSympForm_add_left, heegaardSympForm_eq_zero_of_mem_right
      (rightHandlebodyProj_idem g v) hc, add_zero]
  rw [splitProduct_sympTransvection, splitProduct_of_mem_right hc, hlc, hc, hcv]
  simp only [heegaardSympForm_zero_right, mul_zero, add_zero, zero_add]
  ring

/-- Genus-$2$ transformation of `splitProduct 2` under a transvection along the
handle-connecting meridian-minus-longitude class $c = a_0 - x_0 = ![1, -1, 0, 0]$. -/
theorem splitProduct_two_sympTransvection_connecting (v : Fin 4 → ℤ) :
    splitProduct 2 (sympTransvection 2 ![1, -1, 0, 0] v) =
      splitProduct 2 v - 2 * v 1 * (v 0 + v 1) := by
  simp only [splitProduct_eq_sum, sympTransvection_def, heegaardSympForm, Fin.sum_univ_two,
    evenIdx_two_zero, oddIdx_two_zero, evenIdx_two_one, oddIdx_two_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- Genus-$2$ transformation of `splitProduct 2` under the inverse-orientation transvection
$v \mapsto v - \omega_2(v, c) c$ along $c = a_0 - x_0 = ![1, -1, 0, 0]$. -/
theorem splitProduct_two_sympTransvection_connecting_inv (v : Fin 4 → ℤ) :
    splitProduct 2 (v - heegaardSympForm 2 v ![1, -1, 0, 0] • ![1, -1, 0, 0]) =
      splitProduct 2 v - 2 * v 0 * (v 0 + v 1) := by
  simp only [splitProduct_eq_sum, heegaardSympForm, Fin.sum_univ_two,
    evenIdx_two_zero, oddIdx_two_zero, evenIdx_two_one, oddIdx_two_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- Genus-$2$ transformation of `splitProduct 2` under a transvection along the
cross-handle class $c = a_0 - x_1 = ![1, 0, 0, -1]$. -/
theorem splitProduct_two_sympTransvection_cross (v : Fin 4 → ℤ) :
    splitProduct 2 (sympTransvection 2 ![1, 0, 0, -1] v) =
      splitProduct 2 v + (v 2 - v 1) * (v 2 + v 1) := by
  simp only [splitProduct_eq_sum, sympTransvection_def, heegaardSympForm, Fin.sum_univ_two,
    evenIdx_two_zero, oddIdx_two_zero, evenIdx_two_one, oddIdx_two_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- Genus-$2$ transformation of `splitProduct 2` under the inverse-orientation transvection
$v \mapsto v - \omega_2(v, c) c$ along $c = a_0 - x_1 = ![1, 0, 0, -1]$. -/
theorem splitProduct_two_sympTransvection_cross_inv (v : Fin 4 → ℤ) :
    splitProduct 2 (v - heegaardSympForm 2 v ![1, 0, 0, -1] • ![1, 0, 0, -1]) =
      splitProduct 2 v - (v 2 - v 1) * (v 2 + v 1) := by
  simp only [splitProduct_eq_sum, heegaardSympForm, Fin.sum_univ_two,
    evenIdx_two_zero, oddIdx_two_zero, evenIdx_two_one, oddIdx_two_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

end Heegaard
