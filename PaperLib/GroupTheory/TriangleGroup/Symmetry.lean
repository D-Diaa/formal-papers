module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.GroupTheory.TriangleGroup.Cyclic
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
public import TauCeti.GroupTheory.TriangleGroup.Signatures

import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.TriangleGroup.Dihedral

/-!
# Symmetric Parameter Functoriality, Divisibility Quotients, Free Products, and Finiteness

This module develops the parameter symmetry, divisibility quotients, cuspidal free-product
decomposition, and unconditional finiteness classification of oriented triangle groups
$\Delta(a, b, c)$ across all parameter triples $(a, b, c) \in \mathbb{N}^3$, extending
`TauCeti.GroupTheory.TriangleGroup`.

## Main declarations

- `TauCeti.TriangleGroup.y_mul_x_mul_z`, `TauCeti.TriangleGroup.x_mul_z_mul_y`,
  `TauCeti.TriangleGroup.y_eq`, `TauCeti.TriangleGroup.x_eq`,
  `TauCeti.TriangleGroup.instFG`, `TauCeti.TriangleGroup.instIsFinitelyPresented`:
  cyclic product identities, generator inversion formulas, finite generation, and finite
  presentation of $\Delta(a, b, c)$.
- `TauCeti.TriangleGroup.gen`, `TauCeti.TriangleGroup.swapXY`, `TauCeti.TriangleGroup.swapYZ`,
  `TauCeti.TriangleGroup.swapXZ`, `TauCeti.TriangleGroup.permEquiv`:
  indexed generators on `Fin 3`, orientation-reversing involutive transposition isomorphisms, and
  the strict functorial signed `Equiv.Perm (Fin 3)` parameter action.
- `TauCeti.TriangleGroup.quotientHom`, `TauCeti.TriangleGroup.ker_quotientHom`,
  `TauCeti.TriangleGroup.quotientMulEquiv`:
  surjective divisibility quotient homomorphisms $\Delta(a, b, c) \twoheadrightarrow
  \Delta(a', b', c')$, exact normal-closure kernel identification, and the induced quotient group
  isomorphism.
- `TauCeti.TriangleGroup.equivCoprodZero`, `TauCeti.TriangleGroup.infinite_zero_right`,
  `TauCeti.TriangleGroup.finite_iff`:
  cuspidal free-product isomorphism $\Delta(a, b, 0) \simeq^* (\mathbb{Z}/a\mathbb{Z}) *
  (\mathbb{Z}/b\mathbb{Z})$, infiniteness at a zero parameter away from $1$, and the unconditional
  finiteness criterion across $\mathbb{N}^3$.
- `TauCeti.TriangleGroup.finite_one_five_zero`, `TauCeti.TriangleGroup.natCard_one_five_zero`,
  `TauCeti.TriangleGroup.infinite_one_zero_zero`, `TauCeti.TriangleGroup.equivOneZeroZero`,
  `TauCeti.TriangleGroup.infinite_three_two_zero`, `TauCeti.TriangleGroup.finite_five_two_three`,
  `TauCeti.TriangleGroup.equivIcosahedralFiveTwoThree`,
  `TauCeti.TriangleGroup.natCard_five_two_three`:
  cuspidal and unsorted sharpness witnesses.
-/

public section

namespace TauCeti.TriangleGroup

/-! ### Cyclic product identities and finite generation -/

section CyclicIdentities

variable (a b c : ℕ)

/-- Cyclic product relation $y x z = 1$ in $\Delta(a, b, c)$. -/
@[simp, grind =]
theorem y_mul_x_mul_z : y a b c * x a b c * z a b c = 1 := by rw [z_eq]; group

/-- Cyclic product relation $x z y = 1$ in $\Delta(a, b, c)$. -/
@[simp, grind =]
theorem x_mul_z_mul_y : x a b c * z a b c * y a b c = 1 := by rw [z_eq]; group

/-- The second generator satisfies $y = (x z)^{-1}$ in $\Delta(a, b, c)$. -/
theorem y_eq : y a b c = (x a b c * z a b c)⁻¹ :=
  eq_inv_of_mul_eq_one_right (x_mul_z_mul_y a b c)

/-- The first generator satisfies $x = (z y)^{-1}$ in $\Delta(a, b, c)$. -/
theorem x_eq : x a b c = (z a b c * y a b c)⁻¹ :=
  eq_inv_of_mul_eq_one_right (z_mul_y_mul_x a b c)

/-- Every oriented triangle group $\Delta(a, b, c)$ is finitely generated. -/
instance instFG : Group.FG (TriangleGroup a b c) :=
  Group.fg_iff.mpr ⟨{x a b c, y a b c}, closure_x_y a b c, by simp⟩

end CyclicIdentities

/-! ### Divisibility quotient homomorphisms and finite presentation -/

section DivisibilityQuotients

/-- Canonical divisibility homomorphism $\Delta(a, b, c) \to \Delta(a', b', c')$ sending
$(x, y, z) \mapsto (x', y', z')$ whenever $a' \mid a$, $b' \mid b$, and $c' \mid c$. -/
def quotientHom {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    TriangleGroup a b c →* TriangleGroup a' b' c' :=
  lift (x a' b' c') (y a' b' c') (z a' b' c')
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_x_dvd a' b' c').trans ha))
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_y_dvd a' b' c').trans hb))
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_z_dvd a' b' c').trans hc))
    (z_mul_y_mul_x a' b' c')

/-- Defining formula for `quotientHom` in terms of `TriangleGroup.lift`. -/
theorem quotientHom_def {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    quotientHom ha hb hc =
      lift (x a' b' c') (y a' b' c') (z a' b' c')
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_x_dvd a' b' c').trans ha))
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_y_dvd a' b' c').trans hb))
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_z_dvd a' b' c').trans hc))
        (z_mul_y_mul_x a' b' c') :=
  (rfl)

/-- Image of the generator $x$ under `quotientHom ha hb hc`. -/
@[simp, grind =]
theorem quotientHom_x {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    quotientHom ha hb hc (x a b c) = x a' b' c' := lift_x ..

/-- Image of the generator $y$ under `quotientHom ha hb hc`. -/
@[simp, grind =]
theorem quotientHom_y {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    quotientHom ha hb hc (y a b c) = y a' b' c' := lift_y ..

/-- Image of the generator $z$ under `quotientHom ha hb hc`. -/
@[simp, grind =]
theorem quotientHom_z {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    quotientHom ha hb hc (z a b c) = z a' b' c' := lift_z ..

/-- Every divisibility homomorphism $\Delta(a, b, c) \to \Delta(a', b', c')$ is surjective. -/
theorem quotientHom_surjective {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    Function.Surjective (quotientHom ha hb hc) := by
  rw [← MonoidHom.range_eq_top, range_eq_closure, quotientHom_x, quotientHom_y]
  exact closure_x_y a' b' c'

/-- The divisibility homomorphism along reflexive divisibilities is the identity. -/
@[simp, grind =]
theorem quotientHom_id (a b c : ℕ) :
    quotientHom (dvd_refl a) (dvd_refl b) (dvd_refl c) = MonoidHom.id (TriangleGroup a b c) := by
  ext <;> simp

/-- Composition of divisibility homomorphisms along $a'' \mid a' \mid a$, $b'' \mid b' \mid b$,
and $c'' \mid c' \mid c$ equals the composite divisibility homomorphism. -/
theorem quotientHom_comp {a b c a' b' c' a'' b'' c'' : ℕ}
    (ha' : a'' ∣ a') (hb' : b'' ∣ b') (hc' : c'' ∣ c')
    (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientHom ha' hb' hc').comp (quotientHom ha hb hc) =
      quotientHom (dvd_trans ha' ha) (dvd_trans hb' hb) (dvd_trans hc' hc) := by
  ext <;> simp

/-- Group isomorphism $\Delta(a, b, c) / \langle\!\langle x^{a'}, y^{b'}, z^{c'} \rangle\!\rangle
\simeq^* \Delta(a', b', c')$ when $a' \mid a$, $b' \mid b$, and $c' \mid c$. -/
def quotientMulEquiv {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (TriangleGroup a b c ⧸
      Subgroup.normalClosure ({x a b c ^ a', y a b c ^ b', z a b c ^ c'} :
        Set (TriangleGroup a b c))) ≃*
      TriangleGroup a' b' c' :=
  let N : Subgroup (TriangleGroup a b c) :=
    Subgroup.normalClosure {x a b c ^ a', y a b c ^ b', z a b c ^ c'}
  MonoidHom.toMulEquiv
    (QuotientGroup.lift N (quotientHom ha hb hc) <|
      Subgroup.normalClosure_le_normal <| by
        rintro g (rfl | rfl | rfl) <;> simp [MonoidHom.mem_ker])
    (lift (QuotientGroup.mk' N (x a b c))
      (QuotientGroup.mk' N (y a b c))
      (QuotientGroup.mk' N (z a b c))
      (by rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure (by simp))
      (by rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure (by simp))
      (by rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure (by simp))
      (by rw [← map_mul, ← map_mul, z_mul_y_mul_x, map_one]))
    (QuotientGroup.monoidHom_ext (N := N) <| by ext <;> simp)
    (by ext <;> simp)

/-- Defining characterization of `quotientMulEquiv` on quotient classes via `QuotientGroup.lift`. -/
theorem quotientMulEquiv_def {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientMulEquiv ha hb hc :
      (TriangleGroup a b c ⧸
        Subgroup.normalClosure ({x a b c ^ a', y a b c ^ b', z a b c ^ c'} :
          Set (TriangleGroup a b c))) →* TriangleGroup a' b' c') =
      QuotientGroup.lift
        (Subgroup.normalClosure {x a b c ^ a', y a b c ^ b', z a b c ^ c'})
        (quotientHom ha hb hc)
        (Subgroup.normalClosure_le_normal <| by
          rintro g (rfl | rfl | rfl) <;> simp [MonoidHom.mem_ker]) :=
  (rfl)

/-- Evaluation of `quotientMulEquiv ha hb hc` on a quotient coset equals `quotientHom`. -/
@[simp, grind =]
theorem quotientMulEquiv_mk {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c)
    (g : TriangleGroup a b c) :
    quotientMulEquiv ha hb hc (QuotientGroup.mk g) = quotientHom ha hb hc g :=
  (rfl)

/-- Inverse image of the generator $x$ under `(quotientMulEquiv ha hb hc).symm`. -/
@[simp, grind =]
theorem quotientMulEquiv_symm_x {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientMulEquiv ha hb hc).symm (x a' b' c') = QuotientGroup.mk (x a b c) :=
  (quotientMulEquiv ha hb hc).symm_apply_eq.2 (by simp)

/-- Inverse image of the generator $y$ under `(quotientMulEquiv ha hb hc).symm`. -/
@[simp, grind =]
theorem quotientMulEquiv_symm_y {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientMulEquiv ha hb hc).symm (y a' b' c') = QuotientGroup.mk (y a b c) :=
  (quotientMulEquiv ha hb hc).symm_apply_eq.2 (by simp)

/-- Inverse image of the generator $z$ under `(quotientMulEquiv ha hb hc).symm`. -/
@[simp, grind =]
theorem quotientMulEquiv_symm_z {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientMulEquiv ha hb hc).symm (z a' b' c') = QuotientGroup.mk (z a b c) :=
  (quotientMulEquiv ha hb hc).symm_apply_eq.2 (by simp)

/-- The kernel of `quotientHom ha hb hc` is the normal closure of $\{x^{a'}, y^{b'}, z^{c'}\}$. -/
theorem ker_quotientHom {a b c a' b' c' : ℕ} (ha : a' ∣ a) (hb : b' ∣ b) (hc : c' ∣ c) :
    (quotientHom ha hb hc).ker =
      Subgroup.normalClosure {x a b c ^ a', y a b c ^ b', z a b c ^ c'} := by
  ext g
  rw [MonoidHom.mem_ker, ← quotientMulEquiv_mk ha hb hc g, MulEquiv.map_eq_one_iff,
    QuotientGroup.eq_one_iff]

/-- Every oriented triangle group $\Delta(a, b, c)$ is finitely presented. -/
instance instIsFinitelyPresented (a b c : ℕ) :
    Group.IsFinitelyPresented (TriangleGroup a b c) :=
  have : Group.IsFinitelyPresented (TriangleGroup 0 0 0) :=
    Group.IsFinitelyPresented.equiv equivFreeGroup.symm
  Group.IsFinitelyPresented.of_surjective
    (quotientHom (dvd_zero a) (dvd_zero b) (dvd_zero c))
    (quotientHom_surjective (dvd_zero a) (dvd_zero b) (dvd_zero c))
    ⟨{x 0 0 0 ^ a, y 0 0 0 ^ b, z 0 0 0 ^ c}, by simp,
      (ker_quotientHom (dvd_zero a) (dvd_zero b) (dvd_zero c)).symm⟩

end DivisibilityQuotients

/-! ### Indexed generators, orientation-reversing transpositions, and signed `S₃` action -/

section ParameterSymmetry

/-- Indexed generator family $(g_0, g_1, g_2) = (x, y, z)$ of $\Delta(a, b, c)$ on `Fin 3`. -/
def gen (a b c : ℕ) : Fin 3 → TriangleGroup a b c
  | 0 => x a b c
  | 1 => y a b c
  | 2 => z a b c

/-- Defining case split for `gen`. -/
theorem gen_def (a b c : ℕ) (i : Fin 3) :
    gen a b c i =
      match i with
      | 0 => x a b c
      | 1 => y a b c
      | 2 => z a b c :=
  (rfl)

/-- The `0`-th indexed generator of $\Delta(a, b, c)$ is $x$. -/
@[simp, grind =]
theorem gen_zero (a b c : ℕ) : gen a b c 0 = x a b c := (rfl)

/-- The `1`-st indexed generator of $\Delta(a, b, c)$ is $y$. -/
@[simp, grind =]
theorem gen_one (a b c : ℕ) : gen a b c 1 = y a b c := (rfl)

/-- The `2`-nd indexed generator of $\Delta(a, b, c)$ is $z$. -/
@[simp, grind =]
theorem gen_two (a b c : ℕ) : gen a b c 2 = z a b c := (rfl)

/-- Power relation $(g_i)^{p_i} = 1$ for the indexed generators of $\Delta(p_0, p_1, p_2)$. -/
@[simp]
theorem gen_pow (p : Fin 3 → ℕ) (i : Fin 3) :
    gen (p 0) (p 1) (p 2) i ^ p i = 1 := by
  fin_cases i <;> simp

private def swapXYHom (a b c : ℕ) : TriangleGroup a b c →* TriangleGroup b a c :=
  lift (y b a c)⁻¹ (x b a c)⁻¹ (z b a c)⁻¹
    (by rw [inv_pow, y_pow, inv_one])
    (by rw [inv_pow, x_pow, inv_one])
    (by rw [inv_pow, z_pow, inv_one])
    (by rw [z_eq]; group)

/-- Orientation-reversing involutive isomorphism $\Delta(a, b, c) \simeq^* \Delta(b, a, c)$
sending $(x, y, z) \mapsto ((y')^{-1}, (x')^{-1}, (z')^{-1})$. -/
def swapXY (a b c : ℕ) : TriangleGroup a b c ≃* TriangleGroup b a c :=
  MonoidHom.toMulEquiv (swapXYHom a b c) (swapXYHom b a c)
    (by ext <;> simp [swapXYHom])
    (by ext <;> simp [swapXYHom])

/-- Defining formula for the underlying homomorphism of `swapXY`. -/
theorem swapXY_def (a b c : ℕ) :
    (swapXY a b c : TriangleGroup a b c →* TriangleGroup b a c) =
      lift (y b a c)⁻¹ (x b a c)⁻¹ (z b a c)⁻¹
        (by rw [inv_pow, y_pow, inv_one])
        (by rw [inv_pow, x_pow, inv_one])
        (by rw [inv_pow, z_pow, inv_one])
        (by rw [z_eq]; group) :=
  (rfl)

/-- Image of the generator $x$ under `swapXY a b c`. -/
@[simp, grind =]
theorem swapXY_x (a b c : ℕ) : swapXY a b c (x a b c) = (y b a c)⁻¹ := by simp [swapXY, swapXYHom]

/-- Image of the generator $y$ under `swapXY a b c`. -/
@[simp, grind =]
theorem swapXY_y (a b c : ℕ) : swapXY a b c (y a b c) = (x b a c)⁻¹ := by simp [swapXY, swapXYHom]

/-- Image of the generator $z$ under `swapXY a b c`. -/
@[simp, grind =]
theorem swapXY_z (a b c : ℕ) : swapXY a b c (z a b c) = (z b a c)⁻¹ := by simp [swapXY, swapXYHom]

/-- The inverse of `swapXY a b c` is `swapXY b a c`. -/
@[simp, grind =]
theorem swapXY_symm (a b c : ℕ) : (swapXY a b c).symm = swapXY b a c := (rfl)

/-- Involution identity `swapXY b a c (swapXY a b c g) = g`. -/
@[simp, grind =]
theorem swapXY_swapXY (a b c : ℕ) (g : TriangleGroup a b c) :
    swapXY b a c (swapXY a b c g) = g :=
  (swapXY a b c).symm_apply_apply g

private def swapYZHom (a b c : ℕ) : TriangleGroup a b c →* TriangleGroup a c b :=
  lift (x a c b)⁻¹ (z a c b)⁻¹ (y a c b)⁻¹
    (by rw [inv_pow, x_pow, inv_one])
    (by rw [inv_pow, z_pow, inv_one])
    (by rw [inv_pow, y_pow, inv_one])
    (by rw [z_eq]; group)

/-- Orientation-reversing involutive isomorphism $\Delta(a, b, c) \simeq^* \Delta(a, c, b)$
sending $(x, y, z) \mapsto ((x')^{-1}, (z')^{-1}, (y')^{-1})$. -/
def swapYZ (a b c : ℕ) : TriangleGroup a b c ≃* TriangleGroup a c b :=
  MonoidHom.toMulEquiv (swapYZHom a b c) (swapYZHom a c b)
    (by ext <;> simp [swapYZHom])
    (by ext <;> simp [swapYZHom])

/-- Defining formula for the underlying homomorphism of `swapYZ`. -/
theorem swapYZ_def (a b c : ℕ) :
    (swapYZ a b c : TriangleGroup a b c →* TriangleGroup a c b) =
      lift (x a c b)⁻¹ (z a c b)⁻¹ (y a c b)⁻¹
        (by rw [inv_pow, x_pow, inv_one])
        (by rw [inv_pow, z_pow, inv_one])
        (by rw [inv_pow, y_pow, inv_one])
        (by rw [z_eq]; group) :=
  (rfl)

/-- Image of the generator $x$ under `swapYZ a b c`. -/
@[simp, grind =]
theorem swapYZ_x (a b c : ℕ) : swapYZ a b c (x a b c) = (x a c b)⁻¹ := by simp [swapYZ, swapYZHom]

/-- Image of the generator $y$ under `swapYZ a b c`. -/
@[simp, grind =]
theorem swapYZ_y (a b c : ℕ) : swapYZ a b c (y a b c) = (z a c b)⁻¹ := by simp [swapYZ, swapYZHom]

/-- Image of the generator $z$ under `swapYZ a b c`. -/
@[simp, grind =]
theorem swapYZ_z (a b c : ℕ) : swapYZ a b c (z a b c) = (y a c b)⁻¹ := by simp [swapYZ, swapYZHom]

/-- The inverse of `swapYZ a b c` is `swapYZ a c b`. -/
@[simp, grind =]
theorem swapYZ_symm (a b c : ℕ) : (swapYZ a b c).symm = swapYZ a c b := (rfl)

/-- Involution identity `swapYZ a c b (swapYZ a b c g) = g`. -/
@[simp, grind =]
theorem swapYZ_swapYZ (a b c : ℕ) (g : TriangleGroup a b c) :
    swapYZ a c b (swapYZ a b c g) = g :=
  (swapYZ a b c).symm_apply_apply g

private def swapXZHom (a b c : ℕ) : TriangleGroup a b c →* TriangleGroup c b a :=
  lift (z c b a)⁻¹ (y c b a)⁻¹ (x c b a)⁻¹
    (by rw [inv_pow, z_pow, inv_one])
    (by rw [inv_pow, y_pow, inv_one])
    (by rw [inv_pow, x_pow, inv_one])
    (by rw [z_eq]; group)

/-- Orientation-reversing involutive isomorphism $\Delta(a, b, c) \simeq^* \Delta(c, b, a)$
sending $(x, y, z) \mapsto ((z')^{-1}, (y')^{-1}, (x')^{-1})$. -/
def swapXZ (a b c : ℕ) : TriangleGroup a b c ≃* TriangleGroup c b a :=
  MonoidHom.toMulEquiv (swapXZHom a b c) (swapXZHom c b a)
    (by ext <;> simp [swapXZHom])
    (by ext <;> simp [swapXZHom])

/-- Defining formula for the underlying homomorphism of `swapXZ`. -/
theorem swapXZ_def (a b c : ℕ) :
    (swapXZ a b c : TriangleGroup a b c →* TriangleGroup c b a) =
      lift (z c b a)⁻¹ (y c b a)⁻¹ (x c b a)⁻¹
        (by rw [inv_pow, z_pow, inv_one])
        (by rw [inv_pow, y_pow, inv_one])
        (by rw [inv_pow, x_pow, inv_one])
        (by rw [z_eq]; group) :=
  (rfl)

/-- Image of the generator $x$ under `swapXZ a b c`. -/
@[simp, grind =]
theorem swapXZ_x (a b c : ℕ) : swapXZ a b c (x a b c) = (z c b a)⁻¹ := by simp [swapXZ, swapXZHom]

/-- Image of the generator $y$ under `swapXZ a b c`. -/
@[simp, grind =]
theorem swapXZ_y (a b c : ℕ) : swapXZ a b c (y a b c) = (y c b a)⁻¹ := by simp [swapXZ, swapXZHom]

/-- Image of the generator $z$ under `swapXZ a b c`. -/
@[simp, grind =]
theorem swapXZ_z (a b c : ℕ) : swapXZ a b c (z a b c) = (x c b a)⁻¹ := by simp [swapXZ, swapXZHom]

/-- The inverse of `swapXZ a b c` is `swapXZ c b a`. -/
@[simp, grind =]
theorem swapXZ_symm (a b c : ℕ) : (swapXZ a b c).symm = swapXZ c b a := (rfl)

/-- Involution identity `swapXZ c b a (swapXZ a b c g) = g`. -/
@[simp, grind =]
theorem swapXZ_swapXZ (a b c : ℕ) (g : TriangleGroup a b c) :
    swapXZ c b a (swapXZ a b c g) = g :=
  (swapXZ a b c).symm_apply_apply g

private theorem perm_fin_three_cases :
    ∀ σ : Equiv.Perm (Fin 3),
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ (Equiv.Perm.sign σ : ℤ) = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ (Equiv.Perm.sign σ : ℤ) = 1) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ (Equiv.Perm.sign σ : ℤ) = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ (Equiv.Perm.sign σ : ℤ) = -1) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ (Equiv.Perm.sign σ : ℤ) = -1) ∨
      (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ (Equiv.Perm.sign σ : ℤ) = -1) := by
  decide

private theorem gen_zpow_sign_pow_eq_one {p q : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    (hpq : ∀ i, p i = q (σ i)) (i : Fin 3) :
    (gen (q 0) (q 1) (q 2) (σ i) ^ (Equiv.Perm.sign σ : ℤ)) ^ p i = 1 := by
  rw [hpq i, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, gen_pow q (σ i),
    one_zpow]

private theorem gen_sign_prod_eq_one {a b c : ℕ} (σ : Equiv.Perm (Fin 3)) :
    gen a b c (σ 2) ^ (Equiv.Perm.sign σ : ℤ) *
      gen a b c (σ 1) ^ (Equiv.Perm.sign σ : ℤ) *
      gen a b c (σ 0) ^ (Equiv.Perm.sign σ : ℤ) = 1 := by
  rcases perm_fin_three_cases σ with
    ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ |
    ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
    (rw [h0, h1, h2, hs]; simp only [gen_zero, gen_one, gen_two, z_eq]; group)

private def permHomAux (p q : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (hpq : ∀ i, p i = q (σ i)) :
    TriangleGroup (p 0) (p 1) (p 2) →* TriangleGroup (q 0) (q 1) (q 2) :=
  lift
    (gen (q 0) (q 1) (q 2) (σ 0) ^ (Equiv.Perm.sign σ : ℤ))
    (gen (q 0) (q 1) (q 2) (σ 1) ^ (Equiv.Perm.sign σ : ℤ))
    (gen (q 0) (q 1) (q 2) (σ 2) ^ (Equiv.Perm.sign σ : ℤ))
    (gen_zpow_sign_pow_eq_one σ hpq 0)
    (gen_zpow_sign_pow_eq_one σ hpq 1)
    (gen_zpow_sign_pow_eq_one σ hpq 2)
    (gen_sign_prod_eq_one σ)

private theorem permHomAux_gen (p q : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (hpq : ∀ i, p i = q (σ i)) (i : Fin 3) :
    permHomAux p q σ hpq (gen (p 0) (p 1) (p 2) i) =
      gen (q 0) (q 1) (q 2) (σ i) ^ (Equiv.Perm.sign σ : ℤ) := by
  fin_cases i <;> simp [permHomAux]

private theorem permHomAux_comp (p q r : Fin 3 → ℕ) (τ σ : Equiv.Perm (Fin 3))
    (hpq : ∀ i, p i = q (σ i)) (hqr : ∀ j, q j = r (τ j)) :
    (permHomAux q r τ hqr).comp (permHomAux p q σ hpq) =
      permHomAux p r (τ * σ)
        (fun i ↦ (hpq i).trans ((hqr (σ i)).trans (by rw [Equiv.Perm.mul_apply]))) := by
  have hsign : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) =
      (Equiv.Perm.sign (τ * σ) : ℤ) := by
    rw [← Units.val_mul, ← map_mul]
  ext
  · rw [← gen_zero, MonoidHom.comp_apply, permHomAux_gen, map_zpow, permHomAux_gen,
      ← zpow_mul, hsign, ← Equiv.Perm.mul_apply, permHomAux_gen]
  · rw [← gen_one, MonoidHom.comp_apply, permHomAux_gen, map_zpow, permHomAux_gen,
      ← zpow_mul, hsign, ← Equiv.Perm.mul_apply, permHomAux_gen]

private theorem permHomAux_id (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (hp : ∀ i, p i = p (σ i)) (hσ : σ = 1) :
    permHomAux p p σ hp = MonoidHom.id (TriangleGroup (p 0) (p 1) (p 2)) := by
  subst hσ
  ext <;> simp [permHomAux]

/-- Signed `Equiv.Perm (Fin 3)` parameter isomorphism
$\Phi_\sigma : \Delta(p_0, p_1, p_2) \simeq^*
\Delta(p_{\sigma^{-1}(0)}, p_{\sigma^{-1}(1)}, p_{\sigma^{-1}(2)})$
sending $g_i \mapsto (g'_{\sigma(i)})^{\mathrm{sgn}(\sigma)}$. -/
def permEquiv (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    TriangleGroup (p 0) (p 1) (p 2) ≃*
      TriangleGroup (p (σ⁻¹ 0)) (p (σ⁻¹ 1)) (p (σ⁻¹ 2)) :=
  let q : Fin 3 → ℕ := fun j ↦ p (σ⁻¹ j)
  MonoidHom.toMulEquiv
    (permHomAux p q σ (fun i ↦ by simp [q]))
    (permHomAux q p σ⁻¹ (fun j ↦ rfl))
    (by
      rw [permHomAux_comp]
      exact permHomAux_id p (σ⁻¹ * σ) _ (inv_mul_cancel σ))
    (by
      rw [permHomAux_comp]
      exact permHomAux_id q (σ * σ⁻¹) _ (mul_inv_cancel σ))

/-- Action of `permEquiv` on the indexed generator family `gen`. -/
@[simp, grind =]
theorem permEquiv_gen (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permEquiv p σ (gen (p 0) (p 1) (p 2) i) =
      gen (p (σ⁻¹ 0)) (p (σ⁻¹ 1)) (p (σ⁻¹ 2)) (σ i) ^ (Equiv.Perm.sign σ : ℤ) :=
  permHomAux_gen p (fun j ↦ p (σ⁻¹ j)) σ (fun k ↦ by simp) i

/-- Action of `permEquiv p σ` on the generator $x$. -/
@[simp, grind =]
theorem permEquiv_x (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    permEquiv p σ (x (p 0) (p 1) (p 2)) =
      gen (p (σ⁻¹ 0)) (p (σ⁻¹ 1)) (p (σ⁻¹ 2)) (σ 0) ^ (Equiv.Perm.sign σ : ℤ) :=
  permEquiv_gen p σ 0

/-- Action of `permEquiv p σ` on the generator $y$. -/
@[simp, grind =]
theorem permEquiv_y (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    permEquiv p σ (y (p 0) (p 1) (p 2)) =
      gen (p (σ⁻¹ 0)) (p (σ⁻¹ 1)) (p (σ⁻¹ 2)) (σ 1) ^ (Equiv.Perm.sign σ : ℤ) :=
  permEquiv_gen p σ 1

/-- Action of `permEquiv p σ` on the generator $z$. -/
@[simp, grind =]
theorem permEquiv_z (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    permEquiv p σ (z (p 0) (p 1) (p 2)) =
      gen (p (σ⁻¹ 0)) (p (σ⁻¹ 1)) (p (σ⁻¹ 2)) (σ 2) ^ (Equiv.Perm.sign σ : ℤ) :=
  permEquiv_gen p σ 2

/-- Strict identity law $\Phi_{\mathrm{id}} = \mathrm{id}$ for `permEquiv`. -/
@[simp, grind =]
theorem permEquiv_one (p : Fin 3 → ℕ) :
    permEquiv p 1 = MulEquiv.refl (TriangleGroup (p 0) (p 1) (p 2)) := by
  apply MulEquiv.toMonoidHom_injective
  exact permHomAux_id p 1 (fun _ ↦ rfl) rfl

/-- Strict functoriality $\Phi_{\tau\sigma}(g) = \Phi_\tau(\Phi_\sigma(g))$ for `permEquiv`. -/
theorem permEquiv_mul (p : Fin 3 → ℕ) (τ σ : Equiv.Perm (Fin 3))
    (g : TriangleGroup (p 0) (p 1) (p 2)) :
    permEquiv p (τ * σ) g = permEquiv (fun i ↦ p (σ⁻¹ i)) τ (permEquiv p σ g) := by
  have h := permHomAux_comp p (fun j ↦ p (σ⁻¹ j)) (fun k ↦ p ((τ * σ)⁻¹ k)) τ σ
    (fun i ↦ by simp) (fun j ↦ by simp [mul_inv_rev])
  exact DFunLike.congr_fun h.symm g

/-- Bundled `MulEquiv.trans` functoriality $(\Phi_\sigma).\mathrm{trans}(\Phi_\tau) =
\Phi_{\tau\sigma}$ for `permEquiv`. -/
theorem permEquiv_trans (p : Fin 3 → ℕ) (τ σ : Equiv.Perm (Fin 3)) :
    (permEquiv p σ).trans (permEquiv (fun i ↦ p (σ⁻¹ i)) τ) = permEquiv p (τ * σ) :=
  MulEquiv.ext fun g ↦ (permEquiv_mul p τ σ g).symm

/-- Inverse generator formula for `(permEquiv p σ).symm` via $\sigma^{-1}$. -/
@[simp, grind =]
theorem permEquiv_symm_gen (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (permEquiv p σ).symm (gen (p (σ.symm 0)) (p (σ.symm 1)) (p (σ.symm 2)) j) =
      gen (p 0) (p 1) (p 2) (σ.symm j) ^ (Equiv.Perm.sign σ⁻¹ : ℤ) :=
  permHomAux_gen (fun k ↦ p (σ⁻¹ k)) p σ⁻¹ (fun _ ↦ rfl) j

/-- Inverse characterization $\Phi_{\sigma^{-1}}(\Phi_\sigma(g)) = \Phi_{\sigma^{-1}\sigma}(g)$
for `permEquiv`. -/
theorem permEquiv_inv_apply (p : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (g : TriangleGroup (p 0) (p 1) (p 2)) :
    permEquiv (fun i ↦ p (σ⁻¹ i)) σ⁻¹ (permEquiv p σ g) = permEquiv p (σ⁻¹ * σ) g :=
  (permEquiv_mul p σ⁻¹ σ g).symm

/-- At $\sigma = (0\;1)$, `permEquiv ![a, b, c]` agrees with `swapXY a b c`. -/
theorem permEquiv_swap_zero_one (a b c : ℕ) :
    permEquiv ![a, b, c] (Equiv.swap 0 1) = swapXY a b c := by
  apply MulEquiv.toMonoidHom_injective
  refine hom_ext (![a, b, c] 0) (![a, b, c] 1) (![a, b, c] 2) ?_ ?_
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_x,
      show (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 from by decide,
      show Equiv.swap (0 : Fin 3) 1 0 = 1 from by decide, gen_one, zpow_neg_one]
    exact (swapXY_x a b c).symm
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_y,
      show (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 from by decide,
      show Equiv.swap (0 : Fin 3) 1 1 = 0 from by decide, gen_zero, zpow_neg_one]
    exact (swapXY_y a b c).symm

/-- At $\sigma = (1\;2)$, `permEquiv ![a, b, c]` agrees with `swapYZ a b c`. -/
theorem permEquiv_swap_one_two (a b c : ℕ) :
    permEquiv ![a, b, c] (Equiv.swap 1 2) = swapYZ a b c := by
  apply MulEquiv.toMonoidHom_injective
  refine hom_ext (![a, b, c] 0) (![a, b, c] 1) (![a, b, c] 2) ?_ ?_
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_x,
      show (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) = -1 from by decide,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 from by decide, gen_zero, zpow_neg_one]
    exact (swapYZ_x a b c).symm
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_y,
      show (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) = -1 from by decide,
      show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide, gen_two, zpow_neg_one]
    exact (swapYZ_y a b c).symm

/-- At $\sigma = (0\;2)$, `permEquiv ![a, b, c]` agrees with `swapXZ a b c`. -/
theorem permEquiv_swap_zero_two (a b c : ℕ) :
    permEquiv ![a, b, c] (Equiv.swap 0 2) = swapXZ a b c := by
  apply MulEquiv.toMonoidHom_injective
  refine hom_ext (![a, b, c] 0) (![a, b, c] 1) (![a, b, c] 2) ?_ ?_
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_x,
      show (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) = -1 from by decide,
      show Equiv.swap (0 : Fin 3) 2 0 = 2 from by decide, gen_two, zpow_neg_one]
    exact (swapXZ_x a b c).symm
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_y,
      show (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) = -1 from by decide,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 from by decide, gen_one, zpow_neg_one]
    exact (swapXZ_y a b c).symm

/-- At the $3$-cycle $(0\;2\;1) = (\mathrm{finRotate}\;3)^{-1}$, `permEquiv ![a, b, c]` agrees with
cyclic rotation `TriangleGroup.rotate`. -/
theorem permEquiv_finRotate_inv (a b c : ℕ) :
    permEquiv ![a, b, c] (finRotate 3)⁻¹ = rotate := by
  apply MulEquiv.toMonoidHom_injective
  refine hom_ext (![a, b, c] 0) (![a, b, c] 1) (![a, b, c] 2) ?_ ?_
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_x,
      show (Equiv.Perm.sign (finRotate 3)⁻¹ : ℤ) = 1 from by decide,
      show (finRotate 3)⁻¹ 0 = 2 from by decide, zpow_one]
    exact (rotate_x (a := a) (b := b) (c := c)).symm
  · rw [MulEquiv.coe_toMonoidHom, permEquiv_y,
      show (Equiv.Perm.sign (finRotate 3)⁻¹ : ℤ) = 1 from by decide,
      show (finRotate 3)⁻¹ 1 = 0 from by decide, zpow_one]
    exact (rotate_y (a := a) (b := b) (c := c)).symm

end ParameterSymmetry

/-! ### Free-product decomposition at $c = 0$ and unconditional finiteness -/

section CoprodAndFiniteness

private theorem zpow_zmod_cast_intCast {G : Type*} [Group G] {n : ℕ} {g : G} (hg : g ^ n = 1)
    (i : ℤ) : g ^ (ZMod.cast (i : ZMod n) : ℤ) = g ^ i := by
  rw [ZMod.coe_intCast, Int.emod_def, zpow_sub, zpow_mul, zpow_natCast, hg, one_zpow, inv_one,
    mul_one]

private def zmodMulHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun k := g ^ (ZMod.cast (Multiplicative.toAdd k) : ℤ)
  map_one' := by
    rw [toAdd_one, ← Int.cast_zero, zpow_zmod_cast_intCast hg, zpow_zero]
  map_mul' k₁ k₂ := by
    set a : ℤ := ZMod.cast (Multiplicative.toAdd k₁)
    set b : ℤ := ZMod.cast (Multiplicative.toAdd k₂)
    have hab : Multiplicative.toAdd (k₁ * k₂) = ((a + b : ℤ) : ZMod n) := by
      rw [toAdd_mul, Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]
    rw [hab, zpow_zmod_cast_intCast hg, zpow_add]

@[simp]
private theorem zmodMulHom_ofAdd_intCast {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1)
    (i : ℤ) : zmodMulHom n g hg (Multiplicative.ofAdd (i : ZMod n)) = g ^ i :=
  zpow_zmod_cast_intCast hg i

@[simp]
private theorem zmodMulHom_ofAdd_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    zmodMulHom n g hg (Multiplicative.ofAdd 1) = g := by
  simpa using zmodMulHom_ofAdd_intCast n g hg 1

/-- Canonical free-product isomorphism
$\Delta(a, b, 0) \simeq^* (\mathbb{Z}/a\mathbb{Z}) * (\mathbb{Z}/b\mathbb{Z})$
(written multiplicatively) sending $x \mapsto \iota_1(1)$, $y \mapsto \iota_2(1)$, and
$z \mapsto (\iota_2(1)\,\iota_1(1))^{-1}$. -/
def equivCoprodZero (a b : ℕ) :
    TriangleGroup a b 0 ≃*
      Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) :=
  MonoidHom.toMulEquiv
    (lift (Monoid.Coprod.inl (Multiplicative.ofAdd 1))
      (Monoid.Coprod.inr (Multiplicative.ofAdd 1))
      (Monoid.Coprod.inr (Multiplicative.ofAdd 1) *
        Monoid.Coprod.inl (Multiplicative.ofAdd 1))⁻¹
      (by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
            map_one])
      (by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
            map_one])
      (pow_zero _)
      (by group))
    (Monoid.Coprod.lift (zmodMulHom a (x a b 0) (x_pow a b 0))
      (zmodMulHom b (y a b 0) (y_pow a b 0)))
    (by ext <;> simp)
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun w ↦ by
        obtain ⟨k, rfl⟩ := Multiplicative.mem_zpowers_ofAdd_one w; simp)
      (MonoidHom.ext fun w ↦ by
        obtain ⟨k, rfl⟩ := Multiplicative.mem_zpowers_ofAdd_one w; simp))

/-- Defining formula for the underlying homomorphism of `equivCoprodZero`. -/
theorem equivCoprodZero_def (a b : ℕ) :
    (equivCoprodZero a b :
      TriangleGroup a b 0 →*
        Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))) =
      lift (Monoid.Coprod.inl (Multiplicative.ofAdd 1))
        (Monoid.Coprod.inr (Multiplicative.ofAdd 1))
        (Monoid.Coprod.inr (Multiplicative.ofAdd 1) *
          Monoid.Coprod.inl (Multiplicative.ofAdd 1))⁻¹
        (by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
              map_one])
        (by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
              map_one])
        (pow_zero _)
        (by group) :=
  (rfl)

/-- Image of the generator $x$ under `equivCoprodZero a b`. -/
@[simp, grind =]
theorem equivCoprodZero_x (a b : ℕ) :
    equivCoprodZero a b (x a b 0) = Monoid.Coprod.inl (Multiplicative.ofAdd 1) := by
  simp [equivCoprodZero]

/-- Image of the generator $y$ under `equivCoprodZero a b`. -/
@[simp, grind =]
theorem equivCoprodZero_y (a b : ℕ) :
    equivCoprodZero a b (y a b 0) = Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  simp [equivCoprodZero]

/-- Image of the generator $z$ under `equivCoprodZero a b`. -/
@[simp, grind =]
theorem equivCoprodZero_z (a b : ℕ) :
    equivCoprodZero a b (z a b 0) =
      (Monoid.Coprod.inr (Multiplicative.ofAdd 1) *
        Monoid.Coprod.inl (Multiplicative.ofAdd 1))⁻¹ := by
  simp [equivCoprodZero]

/-- Inverse image of the left coproduct generator under `(equivCoprodZero a b).symm`. -/
@[simp, grind =]
theorem equivCoprodZero_symm_inl_ofAdd_one (a b : ℕ) :
    (equivCoprodZero a b).symm (Monoid.Coprod.inl (Multiplicative.ofAdd 1)) = x a b 0 :=
  (equivCoprodZero a b).symm_apply_eq.2 (equivCoprodZero_x a b).symm

/-- Inverse image of the right coproduct generator under `(equivCoprodZero a b).symm`. -/
@[simp, grind =]
theorem equivCoprodZero_symm_inr_ofAdd_one (a b : ℕ) :
    (equivCoprodZero a b).symm (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) = y a b 0 :=
  (equivCoprodZero a b).symm_apply_eq.2 (equivCoprodZero_y a b).symm

/-- Whenever $a \neq 1$ and $b \neq 1$, the cuspidal triangle group $\Delta(a, b, 0)$ is
infinite. -/
theorem infinite_zero_right {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    Infinite (TriangleGroup a b 0) := by
  let a' : ℕ := if a = 0 then 2 else a
  let b' : ℕ := if b = 0 then 2 else b
  have ha'2 : 2 ≤ a' := by dsimp [a']; split_ifs <;> omega
  have hb'2 : 2 ≤ b' := by dsimp [b']; split_ifs <;> omega
  have hdvd_a : a' ∣ a := by dsimp [a']; split_ifs with h0 <;> [exact h0 ▸ dvd_zero 2; rfl]
  have hdvd_b : b' ∣ b := by dsimp [b']; split_ifs with h0 <;> [exact h0 ▸ dvd_zero 2; rfl]
  by_cases h22 : a' = 2 ∧ b' = 2
  · obtain ⟨ha2, hb2⟩ := h22
    rw [ha2] at hdvd_a
    rw [hb2] at hdvd_b
    have hcard0 : Nat.card (TriangleGroup 2 2 0) = 0 := by simp
    have hinf22 : Infinite (TriangleGroup 2 2 0) :=
      (Nat.card_eq_zero.mp hcard0).resolve_left (not_isEmpty_of_nonempty _)
    exact Infinite.of_surjective (quotientHom hdvd_a hdvd_b (dvd_zero 0))
      (quotientHom_surjective hdvd_a hdvd_b (dvd_zero 0))
  · have hle : (a' : ℚ)⁻¹ + (b' : ℚ)⁻¹ + (6 : ℚ)⁻¹ ≤ 1 := by
      have h2_le_a : (2 : ℚ) ≤ a' := by exact_mod_cast ha'2
      have h2_le_b : (2 : ℚ) ≤ b' := by exact_mod_cast hb'2
      have ha_inv : (a' : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2_le_a
      have hb_inv : (b' : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2_le_b
      rcases (by omega : 3 ≤ a' ∨ 3 ≤ b') with h3 | h3
      · have h3' : (3 : ℚ) ≤ a' := by exact_mod_cast h3
        have ha3 : (a' : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3'
        linarith
      · have h3' : (3 : ℚ) ≤ b' := by exact_mod_cast h3
        have hb3 : (b' : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3'
        linarith
    have hinf6 : Infinite (TriangleGroup a' b' 6) :=
      infinite_of_inv_add_inv_add_inv_le_one (by omega) (by omega) (by omega) hle
    exact Infinite.of_surjective (quotientHom hdvd_a hdvd_b (dvd_zero 6))
      (quotientHom_surjective hdvd_a hdvd_b (dvd_zero 6))

private def finCondition (a b c : ℕ) : Prop :=
  ((a = 1 ∧ (b ≠ 0 ∨ c ≠ 0)) ∨ (b = 1 ∧ (a ≠ 0 ∨ c ≠ 0)) ∨ (c = 1 ∧ (a ≠ 0 ∨ b ≠ 0))) ∨
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 0 < orbifoldEulerChar a b c)

private theorem finCondition_swapXY {a b c : ℕ} (h : finCondition a b c) :
    finCondition b a c := by
  rcases h with (⟨ha, hbc⟩ | ⟨hb, hac⟩ | ⟨hc, hab⟩) | ⟨ha, hb, hc, hchi⟩
  · exact Or.inl (Or.inr (Or.inl ⟨ha, hbc⟩))
  · exact Or.inl (Or.inl ⟨hb, hac⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨hc, hab.symm⟩))
  · refine Or.inr ⟨hb, ha, hc, ?_⟩
    simp only [orbifoldEulerChar_def] at hchi ⊢
    linarith

private theorem finCondition_swapYZ {a b c : ℕ} (h : finCondition a b c) :
    finCondition a c b := by
  rcases h with (⟨ha, hbc⟩ | ⟨hb, hac⟩ | ⟨hc, hab⟩) | ⟨ha, hb, hc, hchi⟩
  · exact Or.inl (Or.inl ⟨ha, hbc.symm⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨hb, hac⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hc, hab⟩))
  · refine Or.inr ⟨ha, hc, hb, ?_⟩
    simp only [orbifoldEulerChar_def] at hchi ⊢
    linarith

private theorem finite_iff_swapXY (a b c : ℕ) :
    (Finite (TriangleGroup a b c) ↔ finCondition a b c) ↔
      (Finite (TriangleGroup b a c) ↔ finCondition b a c) := by
  have heq : Finite (TriangleGroup a b c) ↔ Finite (TriangleGroup b a c) :=
    (swapXY a b c).toEquiv.finite_iff
  have hcond : finCondition a b c ↔ finCondition b a c :=
    ⟨finCondition_swapXY, finCondition_swapXY⟩
  rw [heq, hcond]

private theorem finite_iff_swapYZ (a b c : ℕ) :
    (Finite (TriangleGroup a b c) ↔ finCondition a b c) ↔
      (Finite (TriangleGroup a c b) ↔ finCondition a c b) := by
  have heq : Finite (TriangleGroup a b c) ↔ Finite (TriangleGroup a c b) :=
    (swapYZ a b c).toEquiv.finite_iff
  have hcond : finCondition a b c ↔ finCondition a c b :=
    ⟨finCondition_swapYZ, finCondition_swapYZ⟩
  rw [heq, hcond]

private theorem finite_iff_one_left (b c : ℕ) :
    Finite (TriangleGroup 1 b c) ↔ finCondition 1 b c := by
  constructor
  · intro hfin
    have hpos : 0 < Nat.gcd b c := by
      have hcard : 0 < Nat.card (TriangleGroup 1 b c) := Nat.card_pos
      rwa [natCard_one] at hcard
    have hbc : b ≠ 0 ∨ c ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hcon with ⟨rfl, rfl⟩
      simp at hpos
    exact Or.inl (Or.inl ⟨rfl, hbc⟩)
  · intro hcond
    have hbc : b ≠ 0 ∨ c ≠ 0 := by
      rcases hcond with (⟨-, hbc⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨-, hb, -, -⟩
      · exact hbc
      · exact Or.inl one_ne_zero
      · exact Or.inr one_ne_zero
      · exact Or.inl hb
    refine finite_one ?_
    rcases hbc with hb | hc
    · exact Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb)
    · exact Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hc)

private theorem finite_iff_sorted_two_le {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Finite (TriangleGroup a b c) ↔ finCondition a b c := by
  have h1 : 1 ≤ a := by omega
  rw [finite_iff_isSphericalParameterSignature h1 hab hbc,
    isSphericalParameterSignature_iff h1 hab hbc]
  constructor
  · intro hchi
    exact Or.inr ⟨by omega, by omega, by omega, hchi⟩
  · rintro ((⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨-, -, -, hchi⟩)
    · omega
    · omega
    · omega
    · exact hchi

/-- **Unconditional finiteness classification of triangle groups across $\mathbb{N}^3$.**
For arbitrary $(a, b, c) \in \mathbb{N}^3$, $\Delta(a, b, c)$ is finite if and only if either
one parameter equals $1$ and the remaining two are not both $0$, or all three parameters are
nonzero with $\chi^{\mathrm{orb}}(a, b, c) > 0$. -/
theorem finite_iff (a b c : ℕ) :
    Finite (TriangleGroup a b c) ↔
      ((a = 1 ∧ (b ≠ 0 ∨ c ≠ 0)) ∨ (b = 1 ∧ (a ≠ 0 ∨ c ≠ 0)) ∨ (c = 1 ∧ (a ≠ 0 ∨ b ≠ 0))) ∨
        (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 0 < orbifoldEulerChar a b c) := by
  change Finite (TriangleGroup a b c) ↔ finCondition a b c
  by_cases h1 : a = 1 ∨ b = 1 ∨ c = 1
  · rcases h1 with rfl | rfl | rfl
    · exact finite_iff_one_left b c
    · rw [finite_iff_swapXY]
      exact finite_iff_one_left a c
    · rw [finite_iff_swapYZ, finite_iff_swapXY]
      exact finite_iff_one_left a b
  · push Not at h1
    rcases h1 with ⟨ha1, hb1, hc1⟩
    by_cases h0 : a = 0 ∨ b = 0 ∨ c = 0
    · have hnot_cond : ¬ finCondition a b c := by
        rintro ((⟨ha, -⟩ | ⟨hb, -⟩ | ⟨hc, -⟩) | ⟨ha, hb, hc, -⟩)
        · exact ha1 ha
        · exact hb1 hb
        · exact hc1 hc
        · rcases h0 with rfl | rfl | rfl <;> contradiction
      have hinf : Infinite (TriangleGroup a b c) := by
        rcases h0 with rfl | rfl | rfl
        · have := infinite_zero_right hc1 hb1
          exact Infinite.of_injective (swapXZ c b 0) (swapXZ c b 0).injective
        · have := infinite_zero_right ha1 hc1
          exact Infinite.of_injective (swapYZ a c 0) (swapYZ a c 0).injective
        · exact infinite_zero_right ha1 hb1
      exact iff_of_false (not_finite_iff_infinite.mpr hinf) hnot_cond
    · push Not at h0
      rcases h0 with ⟨ha0, hb0, hc0⟩
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have hc2 : 2 ≤ c := by omega
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · exact finite_iff_sorted_two_le ha2 hab hbc
        · rw [finite_iff_swapYZ]
          rcases le_total a c with hac | hca
          · exact finite_iff_sorted_two_le ha2 hac hcb
          · rw [finite_iff_swapXY]
            exact finite_iff_sorted_two_le hc2 hca hab
      · rw [finite_iff_swapXY]
        rcases le_total a c with hac | hca
        · exact finite_iff_sorted_two_le hb2 hba hac
        · rw [finite_iff_swapYZ]
          rcases le_total b c with hbc | hcb
          · exact finite_iff_sorted_two_le hb2 hbc hca
          · rw [finite_iff_swapXY]
            exact finite_iff_sorted_two_le hc2 hcb hba

end CoprodAndFiniteness

/-! ### Sharpness witnesses at cuspidal and unsorted parameters -/

section Witnesses

/-- The cuspidal triangle group $\Delta(1, 5, 0)$ is finite despite having a zero parameter. -/
theorem finite_one_five_zero : Finite (TriangleGroup 1 5 0) :=
  (finite_iff 1 5 0).mpr (Or.inl (Or.inl ⟨rfl, Or.inl (by decide)⟩))

/-- The cuspidal triangle group $\Delta(1, 5, 0)$ has cardinality $5$. -/
theorem natCard_one_five_zero : Nat.card (TriangleGroup 1 5 0) = 5 := by
  simp

/-- The doubly cuspidal triangle group $\Delta(1, 0, 0)$ is isomorphic to the infinite cyclic
group $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$ (written multiplicatively). -/
noncomputable def equivOneZeroZero : TriangleGroup 1 0 0 ≃* Multiplicative (ZMod 0) :=
  equivCyclic 0 0

/-- Defining formula for `equivOneZeroZero` as `equivCyclic 0 0`. -/
theorem equivOneZeroZero_def : equivOneZeroZero = equivCyclic 0 0 := (rfl)

/-- Image of the generator $y$ under `equivOneZeroZero`. -/
@[simp, grind =]
theorem equivOneZeroZero_y : equivOneZeroZero (y 1 0 0) = Multiplicative.ofAdd 1 :=
  equivCyclic_y 0 0

/-- Inverse image of `Multiplicative.ofAdd 1` under `equivOneZeroZero.symm`. -/
@[simp, grind =]
theorem equivOneZeroZero_symm_ofAdd_one :
    equivOneZeroZero.symm (Multiplicative.ofAdd 1) = y 1 0 0 :=
  equivCyclic_symm_ofAdd_one 0 0

/-- The doubly cuspidal triangle group $\Delta(1, 0, 0)$ is infinite. -/
theorem infinite_one_zero_zero : Infinite (TriangleGroup 1 0 0) :=
  not_finite_iff_infinite.mp <| by
    rw [finite_iff]
    norm_num [orbifoldEulerChar_def]

/-- The modular cuspidal triangle group $\Delta(3, 2, 0) \simeq^* (\mathbb{Z}/3\mathbb{Z}) *
(\mathbb{Z}/2\mathbb{Z})$ is infinite. -/
theorem infinite_three_two_zero : Infinite (TriangleGroup 3 2 0) :=
  infinite_zero_right (by decide) (by decide)

/-- The unsorted polyhedral triangle group $\Delta(5, 2, 3)$ is finite. -/
theorem finite_five_two_three : Finite (TriangleGroup 5 2 3) :=
  (finite_iff 5 2 3).mpr (Or.inr ⟨by decide, by decide, by decide, by
    rw [orbifoldEulerChar_def]
    norm_num⟩)

/-- Group isomorphism $\Delta(5, 2, 3) \simeq^* \mathfrak{A}_5$ obtained by composing cyclic
rotation $\Delta(5, 2, 3) \simeq^* \Delta(2, 3, 5)$ with `equivIcosahedral`. -/
noncomputable def equivIcosahedralFiveTwoThree :
    TriangleGroup 5 2 3 ≃* alternatingGroup (Fin 5) :=
  rotate.trans equivIcosahedral

/-- Defining formula for `equivIcosahedralFiveTwoThree`. -/
theorem equivIcosahedralFiveTwoThree_def :
    equivIcosahedralFiveTwoThree = rotate.trans equivIcosahedral := (rfl)

/-- Coercion of `equivIcosahedralFiveTwoThree g` to `Equiv.Perm (Fin 5)` agrees with
`icosahedralRep (rotate g)`. -/
@[simp, grind =]
theorem coe_equivIcosahedralFiveTwoThree_apply (g : TriangleGroup 5 2 3) :
    (equivIcosahedralFiveTwoThree g : Equiv.Perm (Fin 5)) = icosahedralRep (rotate g) := by
  simp [equivIcosahedralFiveTwoThree]

/-- The unsorted polyhedral triangle group $\Delta(5, 2, 3)$ has cardinality $60$. -/
@[simp, grind =]
theorem natCard_five_two_three : Nat.card (TriangleGroup 5 2 3) = 60 := by
  rw [Nat.card_congr rotate.toEquiv, natCard_two_three_five]

end Witnesses

end TauCeti.TriangleGroup

end
