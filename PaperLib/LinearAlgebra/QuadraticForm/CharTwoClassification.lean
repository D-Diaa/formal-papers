module

public import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.LinearAlgebra.QuadraticForm.Prod

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# Characteristic-Two Hyperbolic Splitting and Classification of Quadratic Forms

Over any commutative ring `R`, `QuadraticForm.hyperbolicPlaneForm R` (`(x, y) ↦ x * y`) and
`QuadraticForm.hyperbolicSpace R n` (`(u, v) ↦ ∑ i, u i * v i`) have nondegenerate polar bilinear
forms in all characteristics and agree with `QuadraticForm.dualProd`. Any hyperbolic pair `e, f`
splits off an isometric copy of `hyperbolicPlaneForm R` with nondegenerate polar complement when
`Q.polarBilin` is nondegenerate. Over any field `K` of char `2` satisfying
`∀ c : K, ∃ x : K, x ^ 2 + x = c` (e.g. separably or algebraically closed fields of char `2`),
every finite-dimensional quadratic form with nondegenerate polar bilinear form has even dimension
and is isometric to `QuadraticForm.hyperbolicSpace K (Module.finrank K V / 2)`.

## Main declarations

* `QuadraticForm.hyperbolicPlaneForm`, `QuadraticForm.hyperbolicPlaneFormEquivDualProd`,
  `QuadraticForm.hyperbolicPlaneFormZModTwoEquiv`,
  `QuadraticForm.nondegenerate_polarBilin_hyperbolicPlaneForm`,
  `QuadraticForm.hyperbolicSpace`, `QuadraticForm.hyperbolicSpaceEquivPi`,
  `QuadraticForm.hyperbolicSpaceEquivDualProd`,
  `QuadraticForm.nondegenerate_polarBilin_hyperbolicSpace`,
  `QuadraticForm.hyperbolicSpace_zero_equiv`,
  `QuadraticForm.hyperbolicSpace_one_equiv_hyperbolicPlaneForm`,
  `QuadraticForm.hyperbolicSpace_add_equiv`.
* `QuadraticForm.hyperbolicPlaneFormIsometryEquivSpanPair`,
  `QuadraticForm.equivalent_restrict_span_pair_hyperbolicPlaneForm`,
  `QuadraticForm.isCompl_span_pair_orthogonal_polarBilin`,
  `QuadraticForm.equivalent_hyperbolicPlaneForm_prod_restrict_orthogonal`,
  `QuadraticForm.nondegenerate_polarBilin_restrict_orthogonal_span_pair`,
  `QuadraticForm.exists_hyperbolicPair_of_polarBilin_nondegenerate`.
* `Field.exists_sq_add_self_eq_of_isSepClosed`,
  `QuadraticForm.exists_ne_zero_apply_eq_zero_of_polarBilin_nondegenerate`,
  `QuadraticForm.exists_ne_zero_apply_eq_zero_of_finrank_pos`,
  `QuadraticForm.not_anisotropic_of_polarBilin_nondegenerate`,
  `QuadraticForm.equivalent_hyperbolicSpace_of_polarBilin_nondegenerate`,
  `QuadraticForm.even_finrank_and_equivalent_hyperbolicSpace`,
  `QuadraticForm.equivalent_iff_finrank_eq_of_polarBilin_nondegenerate`,
  `QuadraticForm.equivalent_hyperbolicSpace_iff_finrank_eq_two_mul`,
  `QuadraticForm.equivalent_hyperbolicSpace_of_charTwo_of_isSepClosed`,
  `QuadraticForm.equivalent_iff_finrank_eq_of_charTwo_of_isSepClosed`,
  `QuadraticForm.equivalent_hyperbolicSpace_of_charTwo_of_isAlgClosed`,
  `QuadraticForm.equivalent_iff_finrank_eq_of_charTwo_of_isAlgClosed`.
* `QuadraticForm.arfOneFormOver`, `QuadraticForm.arfOneForm`,
  `QuadraticForm.nondegenerate_polarBilin_arfOneForm`, `QuadraticForm.anisotropic_arfOneForm`,
  `QuadraticForm.not_equivalent_arfOneForm_hyperbolicSpace_one`,
  `QuadraticForm.arfOneFormOver_algebraicClosure_zmod_two_witness`.
-/

@[expose] public section

open QuadraticMap

namespace QuadraticForm

/-! ### 1. Characteristic-free hyperbolic plane and hyperbolic spaces -/

section HyperbolicModel
variable (R : Type*) [CommRing R]

/-- The standard characteristic-free hyperbolic plane `Q(x, y) = x * y` on `R × R`. -/
def hyperbolicPlaneForm : QuadraticForm R (R × R) :=
  QuadraticMap.linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R)

/-- Definitional formula for `QuadraticForm.hyperbolicPlaneForm`. -/
theorem hyperbolicPlaneForm_def : hyperbolicPlaneForm R =
    QuadraticMap.linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R) := rfl

@[simp, grind =] theorem hyperbolicPlaneForm_apply (x : R × R) :
    hyperbolicPlaneForm R x = x.1 * x.2 := rfl

@[simp, grind =] theorem polar_hyperbolicPlaneForm (x y : R × R) :
    polar (hyperbolicPlaneForm R) x y = x.1 * y.2 + x.2 * y.1 := by
  simp only [polar, hyperbolicPlaneForm_apply, Prod.fst_add, Prod.snd_add]; ring

@[grind =] theorem polarBilin_hyperbolicPlaneForm_apply (x y : R × R) :
    (hyperbolicPlaneForm R).polarBilin x y = x.1 * y.2 + x.2 * y.1 :=
  polar_hyperbolicPlaneForm R x y

/-- The polar bilinear form of `hyperbolicPlaneForm R` is nondegenerate over any `CommRing R`. -/
theorem nondegenerate_polarBilin_hyperbolicPlaneForm :
    (hyperbolicPlaneForm R).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isSymm_polarBilin (hyperbolicPlaneForm R)).isRefl).mpr fun x hx ↦ Prod.ext ?_ ?_
  · simpa [polarBilin_hyperbolicPlaneForm_apply] using hx (0, 1)
  · simpa [polarBilin_hyperbolicPlaneForm_apply] using hx (1, 0)

/-- `QuadraticForm.hyperbolicPlaneForm R` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_hyperbolicPlaneForm : (hyperbolicPlaneForm R).Nondegenerate :=
  nondegenerate_of_ker_polarBilin_eq_bot <| LinearMap.ker_eq_bot'.mpr fun x hx ↦
    (nondegenerate_polarBilin_hyperbolicPlaneForm R).1 x fun y ↦ by
      simpa using LinearMap.congr_fun hx y

/-- Isometric equivalence between `hyperbolicPlaneForm R` and `QuadraticForm.dualProd R R`. -/
def hyperbolicPlaneFormEquivDualProd :
    (hyperbolicPlaneForm R).IsometryEquiv (QuadraticForm.dualProd R R) where
  toFun p := (p.1 • LinearMap.id, p.2); invFun q := (q.1 1, q.2)
  map_add' _ _ := Prod.ext (by ext; simp) rfl; map_smul' _ _ := Prod.ext (by ext; simp) rfl
  left_inv p := Prod.ext (by simp) rfl
  right_inv q := Prod.ext (LinearMap.ext fun t ↦ by
    change (q.1 1 • (LinearMap.id : R →ₗ[R] R)) t = q.1 t
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm, ← smul_eq_mul,
      ← map_smul, smul_eq_mul, mul_one]) rfl
  map_app' p := by change (p.1 • (LinearMap.id : R →ₗ[R] R)) p.2 = _; simp

@[simp, grind =] theorem hyperbolicPlaneFormEquivDualProd_apply (p : R × R) :
    hyperbolicPlaneFormEquivDualProd R p = (p.1 • LinearMap.id, p.2) := rfl

@[simp, grind =] theorem hyperbolicPlaneFormEquivDualProd_symm_apply (q : Module.Dual R R × R) :
    (hyperbolicPlaneFormEquivDualProd R).symm q = (q.1 1, q.2) := rfl

/-- Isometric equivalence between `hyperbolicPlaneForm (ZMod 2)` and
`QuadraticMap.charTwoHyperbolicForm`. -/
def hyperbolicPlaneFormZModTwoEquiv :
    (hyperbolicPlaneForm (ZMod 2)).IsometryEquiv QuadraticMap.charTwoHyperbolicForm where
  toLinearEquiv := (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).symm
  map_app' p := by simp [charTwoHyperbolicForm_apply, hyperbolicPlaneForm_apply]

@[simp, grind =] theorem hyperbolicPlaneFormZModTwoEquiv_apply (p : ZMod 2 × ZMod 2) :
    hyperbolicPlaneFormZModTwoEquiv p = ![p.1, p.2] := rfl

@[simp, grind =] theorem hyperbolicPlaneFormZModTwoEquiv_symm_apply (x : Fin 2 → ZMod 2) :
    hyperbolicPlaneFormZModTwoEquiv.symm x = (x 0, x 1) := rfl

/-- The standard characteristic-free rank-`2n` hyperbolic space `(u, v) ↦ ∑ i, u i * v i` on
`(Fin n → R) × (Fin n → R)`. -/
def hyperbolicSpace (n : ℕ) : QuadraticForm R ((Fin n → R) × (Fin n → R)) :=
  ∑ i : Fin n,
    linMulLin ((LinearMap.proj i).comp (LinearMap.fst R (Fin n → R) (Fin n → R)))
      ((LinearMap.proj i).comp (LinearMap.snd R (Fin n → R) (Fin n → R)))

/-- Definitional formula for `QuadraticForm.hyperbolicSpace`. -/
theorem hyperbolicSpace_def (n : ℕ) : hyperbolicSpace R n = ∑ i : Fin n,
    linMulLin ((LinearMap.proj i).comp (LinearMap.fst R (Fin n → R) (Fin n → R)))
      ((LinearMap.proj i).comp (LinearMap.snd R (Fin n → R) (Fin n → R))) := rfl

@[simp, grind =] theorem hyperbolicSpace_apply (n : ℕ) (x : (Fin n → R) × (Fin n → R)) :
    hyperbolicSpace R n x = ∑ i : Fin n, x.1 i * x.2 i := by simp [hyperbolicSpace]

@[simp, grind =] theorem polar_hyperbolicSpace (n : ℕ) (x y : (Fin n → R) × (Fin n → R)) :
    polar (hyperbolicSpace R n) x y = ∑ i : Fin n, (x.1 i * y.2 i + x.2 i * y.1 i) := by
  simp only [polar, hyperbolicSpace_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[grind =] theorem polarBilin_hyperbolicSpace_apply (n : ℕ) (x y : (Fin n → R) × (Fin n → R)) :
    (hyperbolicSpace R n).polarBilin x y = ∑ i : Fin n, (x.1 i * y.2 i + x.2 i * y.1 i) :=
  polar_hyperbolicSpace R n x y

/-- The polar bilinear form of `hyperbolicSpace R n` is nondegenerate over any `CommRing R`. -/
theorem nondegenerate_polarBilin_hyperbolicSpace (n : ℕ) :
    (hyperbolicSpace R n).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isSymm_polarBilin (hyperbolicSpace R n)).isRefl).mpr fun x hx ↦ ?_
  classical
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa [polarBilin_hyperbolicSpace_apply, Pi.single_apply] using hx (0, Pi.single i 1)
  · simpa [polarBilin_hyperbolicSpace_apply, Pi.single_apply] using hx (Pi.single i 1, 0)

/-- `QuadraticForm.hyperbolicSpace R n` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_hyperbolicSpace (n : ℕ) : (hyperbolicSpace R n).Nondegenerate :=
  nondegenerate_of_ker_polarBilin_eq_bot <| LinearMap.ker_eq_bot'.mpr fun x hx ↦
    (nondegenerate_polarBilin_hyperbolicSpace R n).1 x fun y ↦ by
      simpa using LinearMap.congr_fun hx y

/-- Isometric equivalence between `hyperbolicSpace R n` and
`QuadraticMap.pi fun _ : Fin n ↦ hyperbolicPlaneForm R`. -/
def hyperbolicSpaceEquivPi (n : ℕ) :
    (hyperbolicSpace R n).IsometryEquiv
      (QuadraticMap.pi fun _ : Fin n ↦ hyperbolicPlaneForm R) where
  toFun x i := (x.1 i, x.2 i); invFun y := (fun i ↦ (y i).1, fun i ↦ (y i).2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  map_app' _ := by simp

@[simp, grind =] theorem hyperbolicSpaceEquivPi_apply (n : ℕ)
    (x : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    hyperbolicSpaceEquivPi R n x i = (x.1 i, x.2 i) := rfl

@[simp, grind =] theorem hyperbolicSpaceEquivPi_symm_apply (n : ℕ) (y : Fin n → R × R) :
    (hyperbolicSpaceEquivPi R n).symm y = (fun i ↦ (y i).1, fun i ↦ (y i).2) := rfl

/-- Isometric equivalence between `hyperbolicSpace R n` and
`QuadraticForm.dualProd R (Fin n → R)`. -/
def hyperbolicSpaceEquivDualProd (n : ℕ) :
    (hyperbolicSpace R n).IsometryEquiv (QuadraticForm.dualProd R (Fin n → R)) where
  toFun x := (∑ i : Fin n, x.1 i • LinearMap.proj i, x.2)
  invFun q := (fun i ↦ q.1 (Pi.single i 1), q.2)
  map_add' _ _ := Prod.ext (by simp [add_smul, Finset.sum_add_distrib]) rfl
  map_smul' _ _ := Prod.ext (by simp [Finset.smul_sum, smul_smul]) rfl
  left_inv x := Prod.ext (funext fun j ↦ by simp [Pi.single_apply]) rfl
  right_inv q := Prod.ext (LinearMap.ext fun v ↦ by
    dsimp only
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp [Finset.sum_apply, map_sum, mul_comm]) rfl
  map_app' x := by simp [Finset.sum_apply]

@[simp, grind =] theorem hyperbolicSpaceEquivDualProd_apply (n : ℕ)
    (x : (Fin n → R) × (Fin n → R)) :
    hyperbolicSpaceEquivDualProd R n x = (∑ i : Fin n, x.1 i • LinearMap.proj i, x.2) := rfl

@[simp, grind =] theorem hyperbolicSpaceEquivDualProd_symm_apply (n : ℕ)
    (q : Module.Dual R (Fin n → R) × (Fin n → R)) :
    (hyperbolicSpaceEquivDualProd R n).symm q = (fun i ↦ q.1 (Pi.single i 1), q.2) := rfl

/-- Isometric equivalence between `hyperbolicSpace R 0` and `(0 : QuadraticForm R (Fin 0 → R))`. -/
@[nolint defsWithUnderscore]
def hyperbolicSpace_zero_equiv :
    (hyperbolicSpace R 0).IsometryEquiv (0 : QuadraticForm R (Fin 0 → R)) where
  toFun _ := Fin.elim0; invFun _ := (Fin.elim0, Fin.elim0)
  map_add' _ _ := Subsingleton.elim _ _; map_smul' _ _ := Subsingleton.elim _ _
  left_inv _ := Subsingleton.elim _ _; right_inv _ := Subsingleton.elim _ _; map_app' _ := by simp

@[simp, grind =] theorem hyperbolicSpace_zero_equiv_apply (x : (Fin 0 → R) × (Fin 0 → R)) :
    hyperbolicSpace_zero_equiv R x = Fin.elim0 := rfl

@[simp, grind =] theorem hyperbolicSpace_zero_equiv_symm_apply (y : Fin 0 → R) :
    (hyperbolicSpace_zero_equiv R).symm y = (Fin.elim0, Fin.elim0) := rfl

/-- Isometric equivalence between `hyperbolicSpace R 1` and `hyperbolicPlaneForm R`. -/
@[nolint defsWithUnderscore]
def hyperbolicSpace_one_equiv_hyperbolicPlaneForm :
    (hyperbolicSpace R 1).IsometryEquiv (hyperbolicPlaneForm R) where
  toFun x := (x.1 0, x.2 0); invFun y := (fun _ ↦ y.1, fun _ ↦ y.2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv _ := rfl; map_app' _ := by simp
  left_inv x := Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem hyperbolicSpace_one_equiv_hyperbolicPlaneForm_apply
    (x : (Fin 1 → R) × (Fin 1 → R)) :
    hyperbolicSpace_one_equiv_hyperbolicPlaneForm R x = (x.1 0, x.2 0) := rfl

@[simp, grind =] theorem hyperbolicSpace_one_equiv_hyperbolicPlaneForm_symm_apply (y : R × R) :
    (hyperbolicSpace_one_equiv_hyperbolicPlaneForm R).symm y = (fun _ ↦ y.1, fun _ ↦ y.2) := rfl

/-- Isometric equivalence between `(hyperbolicSpace R m).prod (hyperbolicSpace R n)` and
`hyperbolicSpace R (m + n)`. -/
@[nolint defsWithUnderscore]
def hyperbolicSpace_add_equiv (m n : ℕ) :
    ((hyperbolicSpace R m).prod (hyperbolicSpace R n)).IsometryEquiv
      (hyperbolicSpace R (m + n)) where
  toFun x := (Fin.append x.1.1 x.2.1, Fin.append x.1.2 x.2.2)
  invFun y := ((fun i ↦ y.1 (Fin.castAdd n i), fun i ↦ y.2 (Fin.castAdd n i)),
    (fun j ↦ y.1 (Fin.natAdd m j), fun j ↦ y.2 (Fin.natAdd m j)))
  map_add' _ _ := Prod.ext (funext fun i ↦ Fin.addCases (by simp) (by simp) i)
    (funext fun i ↦ Fin.addCases (by simp) (by simp) i)
  map_smul' _ _ := Prod.ext (funext fun i ↦ Fin.addCases (by simp) (by simp) i)
    (funext fun i ↦ Fin.addCases (by simp) (by simp) i)
  left_inv _ := Prod.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
    (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
  right_inv _ := Prod.ext Fin.append_castAdd_natAdd Fin.append_castAdd_natAdd
  map_app' _ := by simp [Fin.sum_univ_add]

@[simp, grind =] theorem hyperbolicSpace_add_equiv_apply (m n : ℕ)
    (x : ((Fin m → R) × (Fin m → R)) × ((Fin n → R) × (Fin n → R))) :
    hyperbolicSpace_add_equiv R m n x = (Fin.append x.1.1 x.2.1, Fin.append x.1.2 x.2.2) := rfl

@[simp, grind =] theorem hyperbolicSpace_add_equiv_symm_apply (m n : ℕ)
    (y : (Fin (m + n) → R) × (Fin (m + n) → R)) :
    (hyperbolicSpace_add_equiv R m n).symm y =
      ((fun i ↦ y.1 (Fin.castAdd n i), fun i ↦ y.2 (Fin.castAdd n i)),
       (fun j ↦ y.1 (Fin.natAdd m j), fun j ↦ y.2 (Fin.natAdd m j))) := rfl
end HyperbolicModel

/-! ### 2. Characteristic-free hyperbolic pair splitting -/

section HyperbolicPairSplitting
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Two isotropic vectors `e, f` with `Q.polarBilin e f = 1` over any commutative ring `R` span
a submodule on which `Q` is isometrically equivalent to `QuadraticForm.hyperbolicPlaneForm R`. -/
@[no_expose]
noncomputable def hyperbolicPlaneFormIsometryEquivSpanPair (Q : QuadraticForm R M) {e f : M}
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    (hyperbolicPlaneForm R).IsometryEquiv (Q.restrict (Submodule.span R {e, f})) := by
  let g : R × R →ₗ[R] M :=
    { toFun := fun p ↦ p.1 • e + p.2 • f
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module }
  have hee : Q.polarBilin e e = 0 := by simp [he]
  have hff : Q.polarBilin f f = 0 := by simp [hf]
  have hfe : Q.polarBilin f e = 1 := by simpa [polar_comm] using hef
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun p hp ↦ by
    have hpe : Q.polarBilin e (g p) = 0 := by rw [hp, map_zero]
    have hpf : Q.polarBilin f (g p) = 0 := by rw [hp, map_zero]
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, hee, hff,
      hef, hfe, mul_zero, zero_add, add_zero, mul_one] at hpe hpf
    exact Prod.ext hpf hpe
  have hrange : LinearMap.range g = Submodule.span R {e, f} := le_antisymm
    (fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.mem_span_pair.mpr ⟨p.1, p.2, rfl⟩)
    (Submodule.span_le.mpr <| Set.insert_subset_iff.mpr
      ⟨⟨(1, 0), by simp [g]⟩, Set.singleton_subset_iff.mpr ⟨(0, 1), by simp [g]⟩⟩)
  exact
    { toLinearEquiv := (LinearEquiv.ofInjective g hinj).trans (LinearEquiv.ofEq _ _ hrange)
      map_app' := fun p ↦ by
        change Q (p.1 • e + p.2 • f) = p.1 * p.2
        rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, he, hf, smul_zero, smul_zero, zero_add,
          zero_add, polar_smul_left, polar_smul_right, show polar Q e f = Q.polarBilin e f from rfl,
          hef, smul_eq_mul, smul_eq_mul, mul_one] }

/-- Over any commutative ring `R`, the restriction of `Q` to the span of a hyperbolic pair
`e, f` (`Q e = Q f = 0`, `Q.polarBilin e f = 1`) is equivalent to `hyperbolicPlaneForm R`. -/
theorem equivalent_restrict_span_pair_hyperbolicPlaneForm (Q : QuadraticForm R M) {e f : M}
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    (Q.restrict (Submodule.span R {e, f})).Equivalent (hyperbolicPlaneForm R) :=
  ⟨(hyperbolicPlaneFormIsometryEquivSpanPair Q he hf hef).symm⟩

/-- Over any commutative ring `R`, the span of a hyperbolic pair `e, f` is complementary to its
polar orthogonal complement. -/
theorem isCompl_span_pair_orthogonal_polarBilin (Q : QuadraticForm R M) {e f : M}
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    IsCompl (Submodule.span R {e, f})
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f})) := by
  have hee : Q.polarBilin e e = 0 := by simp [he]
  have hff : Q.polarBilin f f = 0 := by simp [hf]
  have hfe : Q.polarBilin f e = 1 := by simpa [polar_comm] using hef
  refine ⟨Submodule.disjoint_def.mpr fun v hv hvo ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦
    Submodule.mem_sup.mpr ?_)⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    have h1 := LinearMap.BilinForm.mem_orthogonal_iff.mp hvo e (Submodule.subset_span (by simp))
    have h2 := LinearMap.BilinForm.mem_orthogonal_iff.mp hvo f (Submodule.subset_span (by simp))
    simp only [map_add, map_smul, smul_eq_mul, hee, hff, hef, hfe, mul_zero, zero_add, add_zero,
      mul_one] at h1 h2; simp [h1, h2]
  · set w : M := v - (Q.polarBilin v f • e + Q.polarBilin v e • f)
    refine ⟨Q.polarBilin v f • e + Q.polarBilin v e • f, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, w,
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun p hp ↦ ?_, add_sub_cancel _ _⟩
    let φ : M →ₗ[R] R := Q.polarBilin.flip w
    exact Submodule.span_induction (p := fun q _ ↦ φ q = 0)
      (fun q hq ↦ by rcases hq with rfl | rfl <;> simp [φ, w, hee, hff, hef, hfe, polar_comm])
      (map_zero φ) (fun _ _ _ _ hx hy ↦ by simp [map_add, hx, hy])
      (fun _ _ _ hx ↦ by simp [map_smul, hx]) hp

/-- Over any commutative ring `R`, a hyperbolic pair `e, f` splits `Q` orthogonally as
`(hyperbolicPlaneForm R).prod
  (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f})))`. -/
theorem equivalent_hyperbolicPlaneForm_prod_restrict_orthogonal (Q : QuadraticForm R M) {e f : M}
    (he : Q e = 0) (hf : Q f = 0) (hef : Q.polarBilin e f = 1) :
    Q.Equivalent ((hyperbolicPlaneForm R).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f})))) :=
  QuadraticMap.Equivalent.trans
    ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q _
      (isCompl_span_pair_orthogonal_polarBilin Q he hf hef)).symm⟩
    (QuadraticMap.Equivalent.prod (equivalent_restrict_span_pair_hyperbolicPlaneForm Q he hf hef)
      (QuadraticMap.Equivalent.refl _))

/-- Over any commutative ring `R`, if `Q.polarBilin` is nondegenerate, then the restriction of `Q`
to the polar orthogonal complement of a hyperbolic pair still has nondegenerate polar form. -/
theorem nondegenerate_polarBilin_restrict_orthogonal_span_pair {Q : QuadraticForm R M}
    (hQ : Q.polarBilin.Nondegenerate) {e f : M} (he : Q e = 0) (hf : Q f = 0)
    (hef : Q.polarBilin e f = 1) :
    LinearMap.BilinForm.Nondegenerate ((Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f}))).polarBilin) := by
  rw [show (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f}))).polarBilin =
    LinearMap.BilinForm.restrict Q.polarBilin
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span R {e, f})) from
      LinearMap.BilinForm.ext fun _ _ ↦ rfl]
  exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
    (isSymm_polarBilin Q).isRefl hQ (isCompl_span_pair_orthogonal_polarBilin Q he hf hef)
end HyperbolicPairSplitting

section HyperbolicPairField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over any field `K`, if `Q.polarBilin` is nondegenerate and `e ≠ 0` is isotropic, then there
exists `f : V` forming a hyperbolic pair with `e` (`Q f = 0` and `Q.polarBilin e f = 1`). -/
theorem exists_hyperbolicPair_of_polarBilin_nondegenerate {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : V} (he0 : e ≠ 0) (he : Q e = 0) :
    ∃ f : V, Q f = 0 ∧ Q.polarBilin e f = 1 :=
  exists_isotropic_polar_eq_one_of_radical_eq_bot
    (le_bot_iff.mp (Q.radical_le_ker_polarBilin.trans
      (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ).le)) he0 he
end HyperbolicPairField

end QuadraticForm

/-! ### 3. Artin–Schreier isotropy and characteristic-two classification -/

namespace Field
open Polynomial

/-- Over any separably closed field `K` of characteristic `2`, the Artin–Schreier equation
`x ^ 2 + x = c` has a solution in `K` for every `c : K`. -/
theorem exists_sq_add_self_eq_of_isSepClosed {K : Type*} [Field K] [CharP K 2] [IsSepClosed K]
    (c : K) : ∃ x : K, x ^ 2 + x = c := by
  let p : K[X] := X ^ 2 + X + C c
  have hsep : p.Separable := by
    rw [Separable, show derivative p = 1 by simp [p, CharTwo.add_self_eq_zero]]
    exact isCoprime_one_right
  have hdeg : p.degree ≠ 0 := by
    have hlt : (X + C c : K[X]).degree < (X ^ 2 : K[X]).degree := by
      rw [degree_X_pow]; exact (degree_add_le X (C c)).trans_lt
        (max_lt (by simp [degree_X]) (degree_C_le.trans_lt (by norm_num)))
    rw [show p = X ^ 2 + (X + C c) by simp [p, add_assoc],
      degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; simp
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root p hdeg hsep
  exact ⟨x, CharTwo.add_eq_zero.mp (by simpa [p, IsRoot.def] using hx)⟩
end Field

namespace QuadraticForm

section ArtinSchreierIsotropy
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- Over a char-`2` field `K` with `∀ c : K, ∃ x : K, x ^ 2 + x = c`, any quadratic form with
nondegenerate polar bilinear form on a nontrivial space has a nonzero isotropic vector. -/
theorem exists_ne_zero_apply_eq_zero_of_polarBilin_nondegenerate [Nontrivial V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) : ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  obtain ⟨e, he0⟩ := exists_ne (0 : V)
  by_cases hQe : Q e = 0; · exact ⟨e, he0, hQe⟩
  obtain ⟨u, hu⟩ : ∃ u : V, Q.polarBilin e u ≠ 0 := by
    by_contra h; push Not at h; exact he0 (hQ.1 e h)
  set f : V := (Q.polarBilin e u)⁻¹ • u
  have hef : Q.polarBilin e f = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  by_cases hQf : Q f = 0; · exact ⟨f, fun hf0 ↦ by simp [hf0] at hef, hQf⟩
  obtain ⟨x, hx⟩ := hAS (Q e * Q f)
  refine ⟨x • e + Q e • f, fun hv0 ↦ hQe ?_, ?_⟩
  · have hv := congrArg (Q.polarBilin e) hv0
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, isAlt_polarBilin Q e, hef,
      mul_zero, zero_add, mul_one, map_zero] at hv
  · have hsum : x ^ 2 + x + Q e * Q f = 0 := by rw [hx, CharTwo.add_self_eq_zero]
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, polar_smul_left, polar_smul_right,
      show polar Q e f = Q.polarBilin e f from rfl, hef, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one]
    calc x * x * Q e + Q e * Q e * Q f + x * Q e = Q e * (x ^ 2 + x + Q e * Q f) := by ring
      _ = 0 := by rw [hsum, mul_zero]

/-- Positive-finrank form of `exists_ne_zero_apply_eq_zero_of_polarBilin_nondegenerate`. -/
theorem exists_ne_zero_apply_eq_zero_of_finrank_pos (Q : QuadraticForm K V)
    (hQ : Q.polarBilin.Nondegenerate) (hpos : 0 < Module.finrank K V)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) : ∃ v : V, v ≠ 0 ∧ Q v = 0 :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  exists_ne_zero_apply_eq_zero_of_polarBilin_nondegenerate Q hQ hAS

/-- Over a char-`2` field `K` with `∀ c : K, ∃ x : K, x ^ 2 + x = c`, no quadratic form with
nondegenerate polar bilinear form on a nontrivial space is anisotropic. -/
theorem not_anisotropic_of_polarBilin_nondegenerate [Nontrivial V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) : ¬ Q.Anisotropic :=
  (not_anisotropic_iff_exists Q).mpr
    (exists_ne_zero_apply_eq_zero_of_polarBilin_nondegenerate Q hQ hAS)

private theorem equivalent_hyperbolicSpace_aux (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (Q : QuadraticForm K V), Q.polarBilin.Nondegenerate →
      (∀ c : K, ∃ x : K, x ^ 2 + x = c) → Module.finrank K V = n →
      Q.Equivalent (hyperbolicSpace K (n / 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ Q hQ hAS hn
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton V := Module.finrank_zero_iff.mp hn
      let e := LinearEquiv.ofSubsingleton (R := K) V ((Fin 0 → K) × (Fin 0 → K))
      exact ⟨{ toLinearEquiv := e
               map_app' := fun x ↦ by rw [Subsingleton.elim x 0, map_zero]; simp }⟩
    obtain ⟨e, he0, he⟩ := exists_ne_zero_apply_eq_zero_of_finrank_pos Q hQ
      (hn ▸ Nat.pos_of_ne_zero hn0) hAS
    obtain ⟨f, hf, hef⟩ := exists_hyperbolicPair_of_polarBilin_nondegenerate hQ he0 he
    set U := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f})
    have hsplit := equivalent_hyperbolicPlaneForm_prod_restrict_orthogonal Q he hf hef
    have hU_nd := nondegenerate_polarBilin_restrict_orthogonal_span_pair hQ he hf hef
    have hU_dim : Module.finrank K U + 2 = n := by
      obtain ⟨iso⟩ := hsplit; have hrank := iso.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hrank
      dsimp only [U]; omega
    have hU_eq := ih (Module.finrank K U) (by omega) (Q.restrict U) hU_nd hAS rfl
    have h1 : (hyperbolicPlaneForm K).Equivalent (hyperbolicSpace K 1) :=
      ⟨(hyperbolicSpace_one_equiv_hyperbolicPlaneForm K).symm⟩
    have hadd : ((hyperbolicSpace K 1).prod (hyperbolicSpace K (Module.finrank K U / 2))).Equivalent
        (hyperbolicSpace K (1 + Module.finrank K U / 2)) :=
      ⟨hyperbolicSpace_add_equiv K 1 (Module.finrank K U / 2)⟩
    rw [show 1 + Module.finrank K U / 2 = n / 2 by omega] at hadd
    exact hsplit.trans ((h1.prod hU_eq).trans hadd)

/-- **Characteristic-two classification theorem**: over a field `K` of characteristic `2` with
`∀ c : K, ∃ x : K, x ^ 2 + x = c`, any finite-dimensional quadratic form `Q` with nondegenerate
polar bilinear form is equivalent to `QuadraticForm.hyperbolicSpace K (Module.finrank K V / 2)`. -/
theorem equivalent_hyperbolicSpace_of_polarBilin_nondegenerate [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) :
    Q.Equivalent (hyperbolicSpace K (Module.finrank K V / 2)) :=
  equivalent_hyperbolicSpace_aux (Module.finrank K V) Q hQ hAS rfl

/-- Over a char-`2` field `K` with `∀ c : K, ∃ x : K, x ^ 2 + x = c`, a finite-dimensional
quadratic form with nondegenerate polar bilinear form has even dimension and is equivalent to
`QuadraticForm.hyperbolicSpace K (Module.finrank K V / 2)`. -/
theorem even_finrank_and_equivalent_hyperbolicSpace [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) :
    Even (Module.finrank K V) ∧ Q.Equivalent (hyperbolicSpace K (Module.finrank K V / 2)) :=
  ⟨even_finrank_of_polarBilin_nondegenerate hQ,
    equivalent_hyperbolicSpace_of_polarBilin_nondegenerate Q hQ hAS⟩

/-- Over a char-`2` field `K` with `∀ c : K, ∃ x : K, x ^ 2 + x = c`, two finite-dimensional
quadratic forms with nondegenerate polar bilinear forms are equivalent iff their dimensions
agree. -/
theorem equivalent_iff_finrank_eq_of_polarBilin_nondegenerate
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) :
    Q₁.Equivalent Q₂ ↔ Module.finrank K V₁ = Module.finrank K V₂ := by
  refine ⟨fun ⟨e⟩ ↦ e.toLinearEquiv.finrank_eq, fun hdim ↦ ?_⟩
  have h1 := Q₁.equivalent_hyperbolicSpace_of_polarBilin_nondegenerate hQ₁ hAS
  have h2 := Q₂.equivalent_hyperbolicSpace_of_polarBilin_nondegenerate hQ₂ hAS
  rw [hdim] at h1; exact h1.trans h2.symm

/-- Over a char-`2` field `K` with `∀ c : K, ∃ x : K, x ^ 2 + x = c`, a finite-dimensional
quadratic form `Q` with nondegenerate polar bilinear form is equivalent to `hyperbolicSpace K n`
iff `Module.finrank K V = 2 * n`. -/
theorem equivalent_hyperbolicSpace_iff_finrank_eq_two_mul [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (hAS : ∀ c : K, ∃ x : K, x ^ 2 + x = c) (n : ℕ) :
    Q.Equivalent (hyperbolicSpace K n) ↔ Module.finrank K V = 2 * n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hdim ↦ ?_⟩
  · simpa [Module.finrank_prod, Module.finrank_fin_fun, two_mul] using e.toLinearEquiv.finrank_eq
  · have h := Q.equivalent_hyperbolicSpace_of_polarBilin_nondegenerate hQ hAS
    rwa [hdim, Nat.mul_div_right _ (by omega)] at h
end ArtinSchreierIsotropy

section SepAndAlgClosed
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- Over a separably closed field `K` of characteristic `2`, no quadratic form with nondegenerate
polar bilinear form on a nontrivial space is anisotropic. -/
theorem not_anisotropic_of_charTwo_of_isSepClosed [IsSepClosed K] [Nontrivial V]
    (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) : ¬ Q.Anisotropic :=
  not_anisotropic_of_polarBilin_nondegenerate Q hQ Field.exists_sq_add_self_eq_of_isSepClosed

/-- Over a separably closed field `K` of char `2`, any finite-dimensional quadratic form `Q` with
nondegenerate polar bilinear form is equivalent to `hyperbolicSpace K (Module.finrank K V / 2)`. -/
theorem equivalent_hyperbolicSpace_of_charTwo_of_isSepClosed [IsSepClosed K]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    Q.Equivalent (hyperbolicSpace K (Module.finrank K V / 2)) :=
  equivalent_hyperbolicSpace_of_polarBilin_nondegenerate Q hQ
    Field.exists_sq_add_self_eq_of_isSepClosed

/-- Over a separably closed field `K` of characteristic `2`, two finite-dimensional quadratic forms
with nondegenerate polar bilinear forms are equivalent iff their dimensions agree. -/
@[simp] theorem equivalent_iff_finrank_eq_of_charTwo_of_isSepClosed [IsSepClosed K]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔ Module.finrank K V₁ = Module.finrank K V₂ :=
  equivalent_iff_finrank_eq_of_polarBilin_nondegenerate Q₁ Q₂ hQ₁ hQ₂
    Field.exists_sq_add_self_eq_of_isSepClosed

/-- Over an algebraically closed field `K` of char `2`, any finite-dimensional quadratic form `Q`
with nondegenerate polar bilinear form is equivalent to
`hyperbolicSpace K (Module.finrank K V / 2)`. -/
theorem equivalent_hyperbolicSpace_of_charTwo_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    Q.Equivalent (hyperbolicSpace K (Module.finrank K V / 2)) :=
  equivalent_hyperbolicSpace_of_charTwo_of_isSepClosed Q hQ

/-- Over an algebraically closed field `K` of characteristic `2`, two finite-dimensional quadratic
forms with nondegenerate polar bilinear forms are equivalent iff their dimensions agree. -/
theorem equivalent_iff_finrank_eq_of_charTwo_of_isAlgClosed [IsAlgClosed K]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔ Module.finrank K V₁ = Module.finrank K V₂ :=
  equivalent_iff_finrank_eq_of_charTwo_of_isSepClosed Q₁ Q₂ hQ₁ hQ₂
end SepAndAlgClosed

/-! ### 4. Sharpness over `ZMod 2` and non-vacuity over `AlgebraicClosure (ZMod 2)` -/

section Witnesses

/-- The Arf-invariant-one binary quadratic form `(x, y) ↦ x * x + x * y + y * y` over `R`. -/
def arfOneFormOver (R : Type*) [CommRing R] : QuadraticForm R (R × R) :=
  linMulLin (LinearMap.fst R R R) (LinearMap.fst R R R) +
    linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R) +
    linMulLin (LinearMap.snd R R R) (LinearMap.snd R R R)

/-- Definitional formula for `QuadraticForm.arfOneFormOver`. -/
theorem arfOneFormOver_def (R : Type*) [CommRing R] : arfOneFormOver R =
    linMulLin (LinearMap.fst R R R) (LinearMap.fst R R R) +
      linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R) +
      linMulLin (LinearMap.snd R R R) (LinearMap.snd R R R) := rfl

@[simp, grind =] theorem arfOneFormOver_apply {R : Type*} [CommRing R] (x : R × R) :
    arfOneFormOver R x = x.1 * x.1 + x.1 * x.2 + x.2 * x.2 := rfl

@[simp, grind =] theorem polar_arfOneFormOver_of_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (x y : R × R) : polar (arfOneFormOver R) x y = x.1 * y.2 + x.2 * y.1 := by
  simp only [polar, arfOneFormOver_apply, Prod.fst_add, Prod.snd_add]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination (x.1 * y.1 + x.2 * y.2) * h2

/-- Over any commutative ring `R` of characteristic `2`, the polar bilinear form of
`QuadraticForm.arfOneFormOver R` is nondegenerate. -/
theorem nondegenerate_polarBilin_arfOneFormOver_of_charTwo (R : Type*) [CommRing R] [CharP R 2] :
    (arfOneFormOver R).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isSymm_polarBilin (arfOneFormOver R)).isRefl).mpr fun x hx ↦ Prod.ext ?_ ?_
  · simpa using hx (0, 1)
  · simpa using hx (1, 0)

/-- The Arf-invariant-one anisotropic form `(x, y) ↦ x * x + x * y + y * y` on
`ZMod 2 × ZMod 2`. -/
def arfOneForm : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2) := arfOneFormOver (ZMod 2)

/-- Definitional formula for `QuadraticForm.arfOneForm`. -/
theorem arfOneForm_def : arfOneForm = arfOneFormOver (ZMod 2) := rfl

@[simp, grind =] theorem arfOneForm_apply (x : ZMod 2 × ZMod 2) :
    arfOneForm x = x.1 * x.1 + x.1 * x.2 + x.2 * x.2 := rfl

/-- The polar bilinear form of `QuadraticForm.arfOneForm` is nondegenerate. -/
theorem nondegenerate_polarBilin_arfOneForm : arfOneForm.polarBilin.Nondegenerate :=
  nondegenerate_polarBilin_arfOneFormOver_of_charTwo (ZMod 2)

/-- `QuadraticForm.arfOneForm` on `ZMod 2 × ZMod 2` is anisotropic. -/
theorem anisotropic_arfOneForm : arfOneForm.Anisotropic := by
  rintro ⟨a, b⟩ h; fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Sharpness witness: dropping Artin–Schreier closure breaks the characteristic-`2` hyperbolic
classification, since `arfOneForm` has nondegenerate polar bilinear form on `ZMod 2 × ZMod 2` yet
is not equivalent to `hyperbolicSpace (ZMod 2) 1`. -/
theorem not_equivalent_arfOneForm_hyperbolicSpace_one :
    ¬ arfOneForm.Equivalent (hyperbolicSpace (ZMod 2) 1) := by
  intro heq
  have hhyp : (hyperbolicSpace (ZMod 2) 1).Anisotropic :=
    heq.anisotropic_iff.mp anisotropic_arfOneForm
  have hzero : (![1], ![0]) = (0 : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :=
    hhyp (![1], ![0]) (by simp)
  exact one_ne_zero (congrFun (Prod.ext_iff.mp hzero).1 0)

/-- Non-vacuity witness over `K := AlgebraicClosure (ZMod 2)`: `K` is a characteristic-`2`
separably closed field on which `arfOneFormOver K` has nondegenerate polar bilinear form, is
isotropic, and is equivalent to `hyperbolicSpace K 1` by the classification theorem. -/
theorem arfOneFormOver_algebraicClosure_zmod_two_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := AlgebraicClosure (ZMod 2)
    (arfOneFormOver K).polarBilin.Nondegenerate ∧
      ¬ (arfOneFormOver K).Anisotropic ∧
      (arfOneFormOver K).Equivalent (hyperbolicSpace K 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  have hnd : (arfOneFormOver K).polarBilin.Nondegenerate :=
    nondegenerate_polarBilin_arfOneFormOver_of_charTwo K
  have hnot : ¬ (arfOneFormOver K).Anisotropic :=
    not_anisotropic_of_charTwo_of_isSepClosed (arfOneFormOver K) hnd
  have hrank : Module.finrank K (K × K) / 2 = 1 := by simp [Module.finrank_prod]
  exact ⟨hnd, hnot, hrank ▸ equivalent_hyperbolicSpace_of_charTwo_of_isSepClosed _ hnd⟩
end Witnesses

end QuadraticForm
