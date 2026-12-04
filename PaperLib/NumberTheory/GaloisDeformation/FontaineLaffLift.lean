module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
/-! # Strongly Divisible Fontaine-Laffaille Modules in Short Hodge-Tate Weight Range -/
@[expose] public section
open Module
namespace NumberTheory.GaloisDeformation.FontaineLaffLift
/-! ### 1. Filtered Modules, Graded Pieces, and Short Weight-Range Invariants -/
section FilteredModules
variable {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
/-- An integer-filtered `R'`-module with lower and upper Hodge-Tate weight endpoints. -/
structure FilteredModule (R' M' : Type*) [CommRing R'] [AddCommGroup M'] [Module R' M'] where
  /-- Integer-indexed family of `R'`-submodules `Fil^i M' ≤ M'`. -/
  fil : ℤ → Submodule R' M'
  /-- Lower endpoint `a` of the Hodge-Tate weight window. -/
  minWeight : ℤ
  /-- Upper endpoint `b` of the Hodge-Tate weight window. -/
  maxWeight : ℤ
@[scoped ext] theorem filteredModule_ext {F₁ F₂ : FilteredModule R M} (hfil : F₁.fil = F₂.fil)
    (hmin : F₁.minWeight = F₂.minWeight) (hmax : F₁.maxWeight = F₂.maxWeight) : F₁ = F₂ :=
  match F₁, F₂, hfil, hmin, hmax with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Admissibility: nonempty weight window, decreasing steps, `Fil^a = ⊤`, and `Fil^{b+1} = ⊥`. -/
def IsAdmissibleFiltered (F : FilteredModule R M) : Prop :=
  F.minWeight ≤ F.maxWeight ∧ (∀ i : ℤ, F.fil (i + 1) ≤ F.fil i) ∧
    F.fil F.minWeight = ⊤ ∧ F.fil (F.maxWeight + 1) = ⊥
/-- Short Hodge-Tate weight-range admissibility (`3 ≤ l` and `b - a ≤ l - 2`). -/
def IsShortFiltered (l : ℕ) (F : FilteredModule R M) : Prop :=
  IsAdmissibleFiltered F ∧ 3 ≤ l ∧ F.maxWeight - F.minWeight ≤ (l : ℤ) - 2
/-- Next-step submodule `(Fil^{i+1} M).comap (Fil^i M).subtype` inside `Fil^i M`. -/
def grSubmodule (F : FilteredModule R M) (i : ℤ) : Submodule R (F.fil i) :=
  (F.fil (i + 1)).comap (F.fil i).subtype
/-- Canonical `R`-linear projection `Fil^i M →ₗ[R] gr^i M` onto the `i`-th graded quotient. -/
def grQuotientMap (F : FilteredModule R M) (i : ℤ) : F.fil i →ₗ[R] (F.fil i ⧸ grSubmodule F i) :=
  Submodule.mkQ (grSubmodule F i)
@[scoped simp] theorem ker_grQuotientMap (F : FilteredModule R M) (i : ℤ) :
    LinearMap.ker (grQuotientMap F i) = grSubmodule F i := Submodule.ker_mkQ (grSubmodule F i)
theorem fil_antitone {F : FilteredModule R M} (hF : IsAdmissibleFiltered F) {i j : ℤ}
    (hij : i ≤ j) : F.fil j ≤ F.fil i := by
  have hstep : ∀ n : ℕ, F.fil (i + (n : ℤ)) ≤ F.fil i := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ m ih =>
      exact (congrArg F.fil (by omega : i + ((m + 1 : ℕ) : ℤ) = (i + (m : ℤ)) + 1)).trans_le
        (le_trans (hF.2.1 (i + (m : ℤ))) ih)
  have hcast : ((j - i).natAbs : ℤ) = j - i := Int.natAbs_of_nonneg (sub_nonneg.mpr hij)
  exact (congrArg F.fil (by omega : j = i + ((j - i).natAbs : ℤ))).trans_le (hstep (j - i).natAbs)
theorem fil_eq_top_and_bot_outside {F : FilteredModule R M} (hF : IsAdmissibleFiltered F) (i : ℤ) :
    (i ≤ F.minWeight → F.fil i = ⊤) ∧ (F.maxWeight < i → F.fil i = ⊥) :=
  ⟨fun hi ↦ eq_top_iff.mpr (hF.2.2.1 ▸ fil_antitone hF hi),
    fun hi ↦ eq_bot_iff.mpr (hF.2.2.2 ▸ fil_antitone hF (by omega))⟩
private theorem grSubmodule_eq_top_outside {F : FilteredModule R M} (hF : IsAdmissibleFiltered F)
    {i : ℤ} (hi : i < F.minWeight ∨ F.maxWeight < i) : grSubmodule F i = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  change (x : M) ∈ F.fil (i + 1)
  rcases hi with hlt | hgt
  · rw [(fil_eq_top_and_bot_outside hF (i + 1)).1 (by omega)]
    trivial
  · have hbot := (fil_eq_top_and_bot_outside hF i).2 hgt
    have hx0 : (x : M) = 0 := (Submodule.mem_bot (R := R)).mp (by
      have hx := x.2
      rwa [← hbot])
    exact hx0.symm ▸ Submodule.zero_mem _
/-- Hodge-Tate multiplicity `dim_k gr^i V` of a filtered `k`-vector space `V`. -/
noncomputable def hodgeMultiplicity {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (F : FilteredModule k V) (i : ℤ) : ℕ :=
  finrank k (F.fil i ⧸ grSubmodule F i)
private theorem hodgeMultiplicity_add_finrank_succ {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {F : FilteredModule k V} (hF : IsAdmissibleFiltered F)
    (i : ℤ) : hodgeMultiplicity F i + finrank k (F.fil (i + 1)) = finrank k (F.fil i) := by
  let e : F.fil (i + 1) ≃ₗ[k] grSubmodule F i := LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨⟨x.1, hF.2.1 i x.2⟩, x.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : grSubmodule F i ↦ z.1.1) h),
      fun z ↦ ⟨⟨z.1.1, z.2⟩, rfl⟩⟩
  rw [hodgeMultiplicity, e.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (grSubmodule F i)
theorem sum_hodgeMultiplicity_eq_finrank {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {F : FilteredModule k V} (hF : IsAdmissibleFiltered F) :
    ∑ i ∈ Finset.Icc F.minWeight F.maxWeight, hodgeMultiplicity F i = finrank k V := by
  let a := F.minWeight
  have htele : ∀ n : ℕ, (∑ i ∈ Finset.Icc a (a + (n : ℤ)), hodgeMultiplicity F i) +
      finrank k (F.fil (a + (n : ℤ) + 1)) = finrank k (F.fil a) := fun n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hodgeMultiplicity_add_finrank_succ hF a
    | succ m ih =>
      have hsplit : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (m : ℤ))) := Finset.ext fun x ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : a + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (m : ℤ)) := fun h ↦
        absurd (Finset.mem_Icc.mp h).2 (by omega)
      have hstep := hodgeMultiplicity_add_finrank_succ hF (a + ((m + 1 : ℕ) : ℤ))
      rw [hsplit, Finset.sum_insert hnot]
      rw [show a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) by omega] at ih
      omega
  have hcast := Int.natAbs_of_nonneg (sub_nonneg.mpr hF.1)
  have key := htele (F.maxWeight - a).natAbs
  rwa [show a + ((F.maxWeight - a).natAbs : ℤ) = F.maxWeight by omega,
    hF.2.2.1, hF.2.2.2, finrank_bot, add_zero, finrank_top] at key
/-- Tate weight shift `F(r)` with `Fil^i(F(r)) = Fil^{i+r} F`. -/
def shiftFiltered (F : FilteredModule R M) (r : ℤ) : FilteredModule R M :=
  { fil := fun i ↦ F.fil (i + r), minWeight := F.minWeight - r, maxWeight := F.maxWeight - r }
theorem isShortFiltered_shiftFiltered {l : ℕ} {F : FilteredModule R M} (hF : IsShortFiltered l F)
    (r : ℤ) : IsShortFiltered l (shiftFiltered F r) :=
  ⟨⟨sub_le_sub_right hF.1.1 r,
    fun i ↦ (congrArg F.fil (by ring : i + 1 + r = (i + r) + 1)).trans_le (hF.1.2.1 (i + r)),
    (congrArg F.fil (sub_add_cancel F.minWeight r)).trans hF.1.2.2.1,
    (congrArg F.fil (by ring : F.maxWeight - r + 1 + r = F.maxWeight + 1)).trans hF.1.2.2.2⟩,
    hF.2.1, (sub_sub_sub_cancel_right F.maxWeight F.minWeight r).trans_le hF.2.2⟩
/-- Direct-sum filtration on `M₁ × M₂` over `[min a₁ a₂, max b₁ b₂]`. -/
def prodFiltered (F₁ : FilteredModule R M₁) (F₂ : FilteredModule R M₂) :
    FilteredModule R (M₁ × M₂) where
  fil i := (F₁.fil i).prod (F₂.fil i)
  minWeight := min F₁.minWeight F₂.minWeight
  maxWeight := max F₁.maxWeight F₂.maxWeight
theorem isShortFiltered_prodFiltered {l : ℕ} {F₁ : FilteredModule R M₁} {F₂ : FilteredModule R M₂}
    (h₁ : IsShortFiltered l F₁) (h₂ : IsShortFiltered l F₂)
    (hspread : max F₁.maxWeight F₂.maxWeight - min F₁.minWeight F₂.minWeight ≤ (l : ℤ) - 2) :
    IsShortFiltered l (prodFiltered F₁ F₂) :=
  ⟨⟨le_trans (min_le_left _ _) (le_trans h₁.1.1 (le_max_left _ _)),
    fun i ↦ Submodule.prod_mono (h₁.1.2.1 i) (h₂.1.2.1 i),
    eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ ⟨((fil_eq_top_and_bot_outside h₁.1 _).1 (min_le_left _ _)) ▸
      Submodule.mem_top, ((fil_eq_top_and_bot_outside h₂.1 _).1 (min_le_right _ _)) ▸
      Submodule.mem_top⟩,
    eq_bot_iff.mpr fun ⟨_, _⟩ ⟨hx₁, hx₂⟩ ↦ Prod.ext
      ((Submodule.mem_bot (R := R)).mp (((fil_eq_top_and_bot_outside h₁.1 _).2
        (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))) ▸ hx₁))
      ((Submodule.mem_bot (R := R)).mp (((fil_eq_top_and_bot_outside h₂.1 _).2
        (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))) ▸ hx₂))⟩, h₁.2.1, hspread⟩
end FilteredModules
/-! ### 2. Divided Frobenius Structures, Strong Divisibility, and Adapted Matrices -/
section DividedFrobenius
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}
/-- Filtered `R'`-module equipped with `τ`-semilinear divided Frobenius maps and prime scale `l`. -/
structure DividedFrobeniusModule (R' M' : Type*) [CommRing R'] [AddCommGroup M'] [Module R' M']
    (τ : R' →+* R') where
  /-- Underlying integer-filtered `R'`-module. -/
  toFiltered : FilteredModule R' M'
  /-- Family of `τ`-semilinear divided Frobenius operators `φ_i : Fil^i M' →ₛₗ[τ] M'`. -/
  phi : ∀ i : ℤ, toFiltered.fil i →ₛₗ[τ] M'
  /-- Prime scale `l` governing `φ_i = l • φ_{i+1}` on `Fil^{i+1} M'`. -/
  primeBound : ℕ
@[scoped ext] theorem dividedFrobeniusModule_ext {D₁ D₂ : DividedFrobeniusModule R M σ}
    (hF : D₁.toFiltered = D₂.toFiltered) (hphi : HEq D₁.phi D₂.phi)
    (hl : D₁.primeBound = D₂.primeBound) : D₁ = D₂ :=
  match D₁, D₂, hF, hl, hphi with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, HEq.rfl => rfl
private theorem phi_congr_idx (D : DividedFrobeniusModule R M σ) {i j : ℤ} (hij : i = j) (x : M)
    (hi : x ∈ D.toFiltered.fil i) (hj : x ∈ D.toFiltered.fil j) :
    D.phi i ⟨x, hi⟩ = D.phi j ⟨x, hj⟩ := by
  cases hij
  rfl
/-- Divided Frobenius law: admissible filtration, `2 ≤ l`, and `φ_i(x) = l • φ_{i+1}(x)`. -/
def IsDividedFrobenius (D : DividedFrobeniusModule R M σ) : Prop :=
  IsAdmissibleFiltered D.toFiltered ∧ 2 ≤ D.primeBound ∧
    ∀ (i : ℤ) (x : M) (h1 : x ∈ D.toFiltered.fil i) (h2 : x ∈ D.toFiltered.fil (i + 1)),
      D.phi i ⟨x, h1⟩ = (D.primeBound : R) • D.phi (i + 1) ⟨x, h2⟩
theorem phi_eq_pow_smul {D : DividedFrobeniusModule R M σ} (hD : IsDividedFrobenius D) (i : ℤ)
    (k : ℕ) (x : M) (h1 : x ∈ D.toFiltered.fil i) (h2 : x ∈ D.toFiltered.fil (i + (k : ℤ))) :
    D.phi i ⟨x, h1⟩ = ((D.primeBound : R) ^ k) • D.phi (i + (k : ℤ)) ⟨x, h2⟩ := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_smul]
    exact phi_congr_idx D (by omega) x h1 h2
  | succ m ih =>
    have hm : x ∈ D.toFiltered.fil (i + 1) := fil_antitone hD.1 (by omega) h2
    have heq : (i + 1) + (m : ℤ) = i + ((m + 1 : ℕ) : ℤ) := by omega
    have h2' : x ∈ D.toFiltered.fil ((i + 1) + (m : ℤ)) := heq.symm ▸ h2
    rw [hD.2.2 i x h1 hm, ih (i + 1) hm h2', smul_smul, pow_succ', phi_congr_idx D heq x h2' h2]
/-- Finite-window submodule sum `∑_{i ∈ [a, b]} range(φ_i)` of divided Frobenius images. -/
def phiImageSup [RingHomSurjective σ] (D : DividedFrobeniusModule R M σ) : Submodule R M :=
  (Finset.Icc D.toFiltered.minWeight D.toFiltered.maxWeight).sup fun i ↦ LinearMap.range (D.phi i)
/-- Strong divisibility: `D` is a divided Frobenius module with `phiImageSup D = ⊤`. -/
def IsStronglyDivisible [RingHomSurjective σ] (D : DividedFrobeniusModule R M σ) : Prop :=
  IsDividedFrobenius D ∧ phiImageSup D = ⊤
/-- Strongly divisible Fontaine-Laffaille module in the short weight range `[a, a + l - 2]`. -/
def IsShortStronglyDivisible [RingHomSurjective σ] (D : DividedFrobeniusModule R M σ) : Prop :=
  IsStronglyDivisible D ∧ IsShortFiltered D.primeBound D.toFiltered
theorem range_phi_le_phiImageSup [RingHomSurjective σ] {D : DividedFrobeniusModule R M σ}
    (hD : IsDividedFrobenius D) (i : ℤ) : LinearMap.range (D.phi i) ≤ phiImageSup D := by
  let a := D.toFiltered.minWeight
  by_cases hlow : i < a
  · rintro _ ⟨x, rfl⟩
    let k : ℕ := (a - i).natAbs
    have hc : (k : ℤ) = a - i := Int.natAbs_of_nonneg (by omega)
    have hk : i + (k : ℤ) = a := by omega
    have hmin : (x : M) ∈ D.toFiltered.fil a := hD.1.2.2.1.symm ▸ Submodule.mem_top
    have hik : (x : M) ∈ D.toFiltered.fil (i + (k : ℤ)) := hk.symm ▸ hmin
    rw [phi_eq_pow_smul hD i k x x.2 hik, phi_congr_idx D hk x hik hmin]
    exact Submodule.smul_mem _ _ (Finset.le_sup (f := fun j ↦ LinearMap.range (D.phi j))
      (Finset.mem_Icc.mpr ⟨le_rfl, hD.1.1⟩) ⟨⟨x, hmin⟩, rfl⟩)
  · by_cases hhigh : D.toFiltered.maxWeight < i
    · rintro _ ⟨x, rfl⟩
      have hbot := (fil_eq_top_and_bot_outside hD.1 i).2 hhigh
      have hx0 : (x : M) = 0 := (Submodule.mem_bot (R := R)).mp (by
        have hx := x.2
        rwa [← hbot])
      rw [show x = 0 from Subtype.ext hx0, map_zero]
      exact Submodule.zero_mem _
    · exact Finset.le_sup (f := fun j ↦ LinearMap.range (D.phi j))
        (Finset.mem_Icc.mpr ⟨not_lt.mp hlow, not_lt.mp hhigh⟩)
/-- Coordinate-adapted filtration on `Fin n → R'` determined by a weight vector `w : Fin n → ℤ`. -/
def adaptedFiltered (R' : Type*) [CommRing R'] {n : ℕ} (a b : ℤ) (w : Fin n → ℤ) :
    FilteredModule R' (Fin n → R') where
  fil i :=
    { carrier := {v : Fin n → R' | ∀ j : Fin n, w j < i → v j = 0}, zero_mem' := fun _ _ ↦ rfl,
      add_mem' := fun {_ _} hu hv j hj ↦ by simp [hu j hj, hv j hj],
      smul_mem' := fun _ {_} hu j hj ↦ by simp [hu j hj] }
  minWeight := a
  maxWeight := b
theorem isAdmissibleFiltered_adapted {n : ℕ} {a b : ℤ} {w : Fin n → ℤ} (hab : a ≤ b)
    (hw : ∀ j : Fin n, a ≤ w j ∧ w j ≤ b) : IsAdmissibleFiltered (adaptedFiltered R a b w) :=
  ⟨hab, fun _ _ hv j hj ↦ hv j (by omega),
    eq_top_iff.mpr fun _ _ j hj ↦ absurd hj (not_lt.mpr (hw j).1),
    eq_bot_iff.mpr fun _ hv ↦ (Submodule.mem_bot (R := R)).mpr
      (funext fun j ↦ hv j (lt_of_le_of_lt (hw j).2 (lt_add_one b)))⟩
/-- Filtration-adapted divided Frobenius module on `Fin n → R'` with adapted matrix `A`. -/
def adaptedDividedFrobenius (R' : Type*) [CommRing R'] {n : ℕ} (l : ℕ) (a b : ℤ)
    (w : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) R') :
    DividedFrobeniusModule R' (Fin n → R') (RingHom.id R') where
  toFiltered := adaptedFiltered R' a b w
  phi i :=
    { toFun := fun v ↦ A.mulVec (fun j ↦ ((l : R') ^ (w j - i).natAbs) * (v : Fin n → R') j)
      map_add' := fun _ _ ↦ by
        rw [← Matrix.mulVec_add]
        exact congrArg A.mulVec (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c _ ↦ by
        change A.mulVec _ = c • A.mulVec _
        rw [← Matrix.mulVec_smul]
        exact congrArg A.mulVec (funext fun _ ↦ mul_left_comm _ c _) }
  primeBound := l
theorem isDividedFrobenius_adapted {n : ℕ} {l : ℕ} {a b : ℤ} {w : Fin n → ℤ}
    (A : Matrix (Fin n) (Fin n) R) (hl : 2 ≤ l) (hab : a ≤ b)
    (hw : ∀ j : Fin n, a ≤ w j ∧ w j ≤ b) :
    IsDividedFrobenius (adaptedDividedFrobenius R l a b w A) := by
  refine ⟨isAdmissibleFiltered_adapted hab hw, hl, fun i v _ h2 ↦ ?_⟩
  change A.mulVec _ = (l : R) • A.mulVec _
  rw [← Matrix.mulVec_smul]
  refine congrArg A.mulVec (funext fun j ↦ ?_)
  change ((l : R) ^ (w j - i).natAbs) * v j = (l : R) * (((l : R) ^ (w j - (i + 1)).natAbs) * v j)
  by_cases hj : w j < i + 1
  · rw [h2 j hj, mul_zero, mul_zero, mul_zero]
  · rw [show (w j - i).natAbs = (w j - (i + 1)).natAbs + 1 by omega, pow_succ']
    ring
private theorem mulVecLin_surjective_iff_isUnit_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Function.Surjective (Matrix.mulVecLin A) ↔ IsUnit A.det := by
  refine ⟨fun hsurj ↦ ?_, fun hu y ↦ ⟨A⁻¹.mulVec y, ?_⟩⟩
  · let e : Fin n → (Fin n → R) := fun j ↦ Pi.single j (1 : R)
    let B : Matrix (Fin n) (Fin n) R := Matrix.of fun k j ↦ Classical.choose (hsurj (e j)) k
    have hAB : A * B = 1 := Matrix.ext fun i j ↦ by
      simpa [B, e, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
        using congrFun (Classical.choose_spec (hsurj (e j))) i
    exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
  · change A.mulVec (A⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
theorem isStronglyDivisible_adapted_iff_isUnit_det {n : ℕ} {l : ℕ} {a b : ℤ} {w : Fin n → ℤ}
    (A : Matrix (Fin n) (Fin n) R) (hl : 2 ≤ l) (hab : a ≤ b) (hw : ∀ j, a ≤ w j ∧ w j ≤ b) :
    IsStronglyDivisible (adaptedDividedFrobenius R l a b w A) ↔ IsUnit A.det := by
  have hDF := isDividedFrobenius_adapted A hl hab hw
  have hsup : phiImageSup (adaptedDividedFrobenius R l a b w A) =
      LinearMap.range (Matrix.mulVecLin A) := le_antisymm (Finset.sup_le fun i _ ↦ by
    rintro _ ⟨v, rfl⟩
    exact ⟨fun j ↦ ((l : R) ^ (w j - i).natAbs) * (v : Fin n → R) j, rfl⟩) fun _ ⟨u, hu⟩ ↦ by
    subst hu
    let e : Fin n → (Fin n → R) := fun j ↦ Pi.single j (1 : R)
    rw [show u = ∑ j : Fin n, u j • e j from
      funext fun k ↦ by simp [e, Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ LinearMap.map_smul (Matrix.mulVecLin A) (u j) (e j) ▸ ?_
    have hej : e j ∈ (adaptedFiltered R a b w).fil (w j) := fun k hk ↦
      Pi.single_eq_of_ne (fun hkj ↦ lt_irrefl _ (hkj ▸ hk)) 1
    refine Submodule.smul_mem _ (u j) (Finset.le_sup
      (f := fun i ↦ LinearMap.range ((adaptedDividedFrobenius R l a b w A).phi i))
      (Finset.mem_Icc.mpr (hw j)) ⟨⟨e j, hej⟩, congrArg A.mulVec (funext fun k ↦ ?_)⟩)
    by_cases hkj : k = j
    · simp [e, hkj]
    · simp [e, Pi.single_eq_of_ne hkj]
  rw [IsStronglyDivisible, hsup, LinearMap.range_eq_top, ← mulVecLin_surjective_iff_isUnit_det]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hDF, h⟩⟩
end DividedFrobenius
/-! ### 3. Morphisms, Automatic Filtration Strictness, and Abelian Exactness -/
section StrictnessAndAbelian
variable {R M M₁ M₂ M₃ M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {σ : R →+* R}
  {D₁ : DividedFrobeniusModule R M₁ σ} {D₂ : DividedFrobeniusModule R M₂ σ}
  {D₃ : DividedFrobeniusModule R M₃ σ}
/-- Morphism data between divided Frobenius modules `E₁` and `E₂`. -/
structure FontaineLaffailleHom (E₁ : DividedFrobeniusModule R M₁ σ)
    (E₂ : DividedFrobeniusModule R M₂ σ) where
  /-- Underlying `R`-linear map `M₁ →ₗ[R] M₂`. -/
  toLinearMap : M₁ →ₗ[R] M₂
  /-- Induced `R`-linear maps `Fil^i M₁ →ₗ[R] Fil^i M₂` on every filtration step. -/
  filMap : ∀ i : ℤ, E₁.toFiltered.fil i →ₗ[R] E₂.toFiltered.fil i
@[scoped ext] theorem fontaineLaffailleHom_ext {f g : FontaineLaffailleHom D₁ D₂}
    (h₁ : f.toLinearMap = g.toLinearMap) (h₂ : f.filMap = g.filMap) : f = g :=
  match f, g, h₁, h₂ with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Predicate that `f : FontaineLaffailleHom D₁ D₂` intertwines inclusions and every `φ_i`. -/
def IsFontaineLaffailleHom (f : FontaineLaffailleHom D₁ D₂) : Prop :=
  (∀ (i : ℤ) (x : D₁.toFiltered.fil i), (f.filMap i x : M₂) = f.toLinearMap (x : M₁)) ∧
    (∀ (i : ℤ) (x : D₁.toFiltered.fil i), f.toLinearMap (D₁.phi i x) = D₂.phi i (f.filMap i x))
/-- Identity morphism on a divided Frobenius module `D`. -/
def idFontaineLaffailleHom (D : DividedFrobeniusModule R M σ) : FontaineLaffailleHom D D :=
  { toLinearMap := LinearMap.id, filMap := fun _ ↦ LinearMap.id }
theorem isFontaineLaffailleHom_id (D : DividedFrobeniusModule R M σ) :
    IsFontaineLaffailleHom (idFontaineLaffailleHom D) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of composable `FontaineLaffailleHom`s. -/
def compFontaineLaffailleHom (g : FontaineLaffailleHom D₂ D₃) (f : FontaineLaffailleHom D₁ D₂) :
    FontaineLaffailleHom D₁ D₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  filMap i := (g.filMap i).comp (f.filMap i)
theorem isFontaineLaffailleHom_comp {g : FontaineLaffailleHom D₂ D₃}
    {f : FontaineLaffailleHom D₁ D₂} (hg : IsFontaineLaffailleHom g)
    (hf : IsFontaineLaffailleHom f) : IsFontaineLaffailleHom (compFontaineLaffailleHom g f) :=
  ⟨fun i x ↦ (hg.1 i (f.filMap i x)).trans (congrArg g.toLinearMap (hf.1 i x)),
    fun i x ↦ (congrArg g.toLinearMap (hf.2 i x)).trans (hg.2 i (f.filMap i x))⟩
theorem fontaineLaffailleHom_eq_of_toLinearMap_eq {f g : FontaineLaffailleHom D₁ D₂}
    (hf : IsFontaineLaffailleHom f) (hg : IsFontaineLaffailleHom g)
    (heq : f.toLinearMap = g.toLinearMap) : f = g := by
  refine fontaineLaffailleHom_ext heq (funext fun i ↦ LinearMap.ext fun x ↦ Subtype.ext ?_)
  rw [hf.1 i x, hg.1 i x, heq]
/-- Filtration strictness of a Fontaine-Laffaille morphism: `f(Fil^i M₁) = Fil^i M₂ ⊓ range(f)`. -/
def IsStrictFiltrationHom (f : FontaineLaffailleHom D₁ D₂) : Prop :=
  IsFontaineLaffailleHom f ∧ ∀ i : ℤ, (D₁.toFiltered.fil i).map f.toLinearMap =
    D₂.toFiltered.fil i ⊓ LinearMap.range f.toLinearMap
/-- Kernel divided Frobenius module `kerDividedFrobenius f hf` on `LinearMap.ker f.toLinearMap`. -/
def kerDividedFrobenius (f : FontaineLaffailleHom D₁ D₂) (hf : IsFontaineLaffailleHom f) :
    DividedFrobeniusModule R (LinearMap.ker f.toLinearMap) σ where
  toFiltered :=
    { fil := fun i ↦ (D₁.toFiltered.fil i).comap (LinearMap.ker f.toLinearMap).subtype,
      minWeight := D₁.toFiltered.minWeight, maxWeight := D₁.toFiltered.maxWeight }
  phi i :=
    { toFun := fun x ↦ ⟨D₁.phi i ⟨x.1.1, x.2⟩, by
        change f.toLinearMap (D₁.phi i ⟨x.1.1, x.2⟩) = 0
        rw [hf.2 i ⟨x.1.1, x.2⟩, show f.filMap i ⟨x.1.1, x.2⟩ = 0 from
          Subtype.ext ((hf.1 i ⟨x.1.1, x.2⟩).trans x.1.2), map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (D₁.phi i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun r x ↦ Subtype.ext ((D₁.phi i).map_smulₛₗ r ⟨x.1.1, x.2⟩) }
  primeBound := D₁.primeBound
private theorem isAdmissible_comap {F : FilteredModule R M} (hF : IsAdmissibleFiltered F)
    (N : Submodule R M) : IsAdmissibleFiltered
      { fil := fun i ↦ (F.fil i).comap N.subtype, minWeight := F.minWeight,
        maxWeight := F.maxWeight } :=
  ⟨hF.1, fun i _ hx ↦ hF.2.1 i hx,
    eq_top_iff.mpr fun x _ ↦ (hF.2.2.1 ▸ Submodule.mem_top : x.1 ∈ F.fil F.minWeight),
    eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot (R := R)).mpr (Subtype.ext
      ((Submodule.mem_bot (R := R)).mp (hF.2.2.2 ▸ (hx : x.1 ∈ F.fil (F.maxWeight + 1)))))⟩
section FieldStrictness
variable {k U V V₁ V₂ : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] {τ τ' : k →+* k}
  {D : DividedFrobeniusModule k V τ} {E₁ : DividedFrobeniusModule k V₁ τ}
  {E₂ : DividedFrobeniusModule k V₂ τ}
private theorem finrank_range_add_finrank_ker_semilin [FiniteDimensional k U] [RingHomInvPair τ τ']
    (f : U →ₛₗ[τ] V) :
    finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) = finrank k U := by
  let g := (LinearMap.ker f).liftQ f le_rfl
  have hginj : Function.Injective g := fun q₁ q₂ hxy ↦ Quotient.inductionOn₂' q₁ q₂
    (fun x y h ↦ (Submodule.Quotient.eq _).mpr ((map_sub f x y).trans (sub_eq_zero.mpr h))) hxy
  let b := Basis.ofVectorSpace k (U ⧸ LinearMap.ker f)
  let _ : Fintype (Basis.ofVectorSpaceIndex k (U ⧸ LinearMap.ker f)) := Fintype.ofFinite _
  let v : Basis.ofVectorSpaceIndex k (U ⧸ LinearMap.ker f) → LinearMap.range f :=
    fun i ↦ ⟨g (b i), Submodule.range_liftQ (LinearMap.ker f) f le_rfl ▸ ⟨b i, rfl⟩⟩
  have hli : LinearIndependent k v := linearIndependent_iff'.mpr fun s c hc i hi ↦ by
    have hg0 : g (∑ j ∈ s, τ' (c j) • b j) = 0 := (map_sum g _ _).trans
      ((Finset.sum_congr rfl fun j _ ↦ by
        rw [g.map_smulₛₗ, RingHomInvPair.comp_apply_eq₂]
        rfl).trans ((Submodule.coe_sum _ _ _).symm.trans (congrArg Subtype.val hc)))
    have hb0 := hginj (hg0.trans (map_zero g).symm)
    simpa using congrArg τ (linearIndependent_iff'.mp b.linearIndependent s _ hb0 i hi)
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro ⟨_, ⟨x, rfl⟩⟩ _
    let q := (LinearMap.ker f).mkQ x
    have hv_eq : (⟨f x, LinearMap.mem_range_self f x⟩ : LinearMap.range f) =
        ∑ i, τ (b.repr q i) • v i := Subtype.ext (by
      change g q = (∑ i, τ (b.repr q i) • v i : LinearMap.range f).1
      conv_lhs => rw [← b.sum_repr q]
      rw [map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ g.map_smulₛₗ _ _)
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli hsp), ← finrank_eq_card_basis b]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
private theorem finrank_gradedPi [FiniteDimensional k U] {F : FilteredModule k U}
    (hF : IsAdmissibleFiltered F) :
    finrank k (∀ r : Finset.Icc F.minWeight F.maxWeight, F.fil r.1 ⧸ grSubmodule F r.1) =
      finrank k U := by
  rw [Module.finrank_pi_fintype, Finset.univ_eq_attach, Finset.sum_attach _
    (fun i ↦ finrank k (F.fil i ⧸ grSubmodule F i))]
  exact sum_hodgeMultiplicity_eq_finrank hF
/-- Summed graded divided-Frobenius map `⨁_{i ∈ [a, b]} gr^i V →ₛₗ[τ] V` when `(l : k) = 0`. -/
def gradedPhiSum (E : DividedFrobeniusModule k V τ) (hDF : IsDividedFrobenius E)
    (hchar : (E.primeBound : k) = 0) :
    (∀ r : Finset.Icc E.toFiltered.minWeight E.toFiltered.maxWeight,
      E.toFiltered.fil r.1 ⧸ grSubmodule E.toFiltered r.1) →ₛₗ[τ] V :=
  ∑ r : Finset.Icc E.toFiltered.minWeight E.toFiltered.maxWeight,
    (Submodule.liftQ (grSubmodule E.toFiltered r.1) (E.phi r.1) fun x hx ↦ by
      change E.phi r.1 x = 0
      rw [hDF.2.2 r.1 x x.2 hx, hchar, zero_smul]).comp (LinearMap.proj r)
private theorem gradedPhiSum_single (hDF : IsDividedFrobenius D) (hchar : (D.primeBound : k) = 0)
    {i : ℤ} (hi : i ∈ Finset.Icc D.toFiltered.minWeight D.toFiltered.maxWeight)
    [DecidableEq (Finset.Icc D.toFiltered.minWeight D.toFiltered.maxWeight)]
    (x : D.toFiltered.fil i) :
    gradedPhiSum D hDF hchar (Pi.single ⟨i, hi⟩ (Submodule.Quotient.mk x)) = D.phi i x := by
  simp only [gradedPhiSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, map_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Pi.single_eq_same, Submodule.liftQ_apply]
private theorem range_gradedPhiSum [RingHomSurjective τ] (hDF : IsDividedFrobenius D)
    (hchar : (D.primeBound : k) = 0) :
    LinearMap.range (gradedPhiSum D hDF hchar) = phiImageSup D := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun i hi ↦ ?_)
  · rintro _ ⟨q, rfl⟩
    simp only [gradedPhiSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Finset.le_sup (f := fun j ↦ LinearMap.range (D.phi j))
      r.2 (Quotient.inductionOn' (q r) fun x ↦ ⟨x, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    exact ⟨Pi.single ⟨i, hi⟩ (Submodule.Quotient.mk x), gradedPhiSum_single hDF hchar hi x⟩
theorem bijective_gradedPhiSum_iff [FiniteDimensional k V] [RingHomInvPair τ τ']
    (hDF : IsDividedFrobenius D) (hchar : (D.primeBound : k) = 0) :
    Function.Bijective (gradedPhiSum D hDF hchar) ↔ IsStronglyDivisible D := by
  let Φ := gradedPhiSum D hDF hchar
  have hrn := (finrank_range_add_finrank_ker_semilin (τ' := τ') Φ).trans (finrank_gradedPi hDF.1)
  refine ⟨fun hbij ↦ ⟨hDF, (range_gradedPhiSum hDF hchar) ▸ LinearMap.range_eq_top.mpr hbij.2⟩,
    fun hSD ↦ ?_⟩
  have hsurj := LinearMap.range_eq_top.mp ((range_gradedPhiSum hDF hchar).trans hSD.2)
  change finrank k (LinearMap.range Φ) + finrank k (LinearMap.ker Φ) = finrank k V at hrn
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  have hk0 : finrank k (LinearMap.ker Φ) = 0 := by omega
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0), hsurj⟩
theorem ker_phi_eq_grSubmodule_of_stronglyDivisible [FiniteDimensional k V] [RingHomInvPair τ τ']
    (hSD : IsStronglyDivisible D) (hchar : (D.primeBound : k) = 0) (i : ℤ) :
    LinearMap.ker (D.phi i) = grSubmodule D.toFiltered i := by
  have hle : grSubmodule D.toFiltered i ≤ LinearMap.ker (D.phi i) := fun x hx ↦ by
    change D.phi i x = 0
    rw [hSD.1.2.2 i x x.2 hx, hchar, zero_smul]
  by_cases hi : i ∈ Finset.Icc D.toFiltered.minWeight D.toFiltered.maxWeight
  · refine le_antisymm (fun x hx ↦ ?_) hle
    classical
    have hbij := (bijective_gradedPhiSum_iff (τ' := τ') hSD.1 hchar).mpr hSD
    have hq0 := congrFun (hbij.1 (((gradedPhiSum_single hSD.1 hchar hi x).trans hx).trans
      (map_zero _).symm)) ⟨i, hi⟩
    rwa [Pi.single_eq_same, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at hq0
  · have hout : i < D.toFiltered.minWeight ∨ D.toFiltered.maxWeight < i := by
      simpa only [Finset.mem_Icc, not_and_or, not_le] using hi
    have htop := grSubmodule_eq_top_outside hSD.1.1 hout
    exact htop ▸ le_antisymm le_top (htop ▸ hle)
private def kerGradedMap (f : FontaineLaffailleHom E₁ E₂) (hf : IsFontaineLaffailleHom f)
    (r : Finset.Icc E₁.toFiltered.minWeight E₁.toFiltered.maxWeight) :
    ((kerDividedFrobenius f hf).toFiltered.fil r.1 ⧸
      grSubmodule (kerDividedFrobenius f hf).toFiltered r.1) →ₗ[k]
    (E₁.toFiltered.fil r.1 ⧸ grSubmodule E₁.toFiltered r.1) :=
  Submodule.mapQ (grSubmodule (kerDividedFrobenius f hf).toFiltered r.1)
    (grSubmodule E₁.toFiltered r.1)
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } fun _ hx ↦ hx
private theorem gradedPhiSum_ker_eq (f : FontaineLaffailleHom E₁ E₂)
    (hf : IsFontaineLaffailleHom f) (hDF₁ : IsDividedFrobenius E₁)
    (hDFK : IsDividedFrobenius (kerDividedFrobenius f hf)) (hchar₁ : (E₁.primeBound : k) = 0)
    (q : ∀ r : Finset.Icc (kerDividedFrobenius f hf).toFiltered.minWeight
      (kerDividedFrobenius f hf).toFiltered.maxWeight,
      (kerDividedFrobenius f hf).toFiltered.fil r.1 ⧸
        grSubmodule (kerDividedFrobenius f hf).toFiltered r.1) :
    (gradedPhiSum (kerDividedFrobenius f hf) hDFK hchar₁ q : V₁) =
      gradedPhiSum E₁ hDF₁ hchar₁ (fun r ↦ kerGradedMap f hf r (q r)) := by
  simp only [gradedPhiSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Quotient.inductionOn' (q r) fun _ ↦ rfl
theorem isStronglyDivisible_kerDividedFrobenius [FiniteDimensional k V₁] [RingHomInvPair τ τ']
    {f : FontaineLaffailleHom E₁ E₂} (hf : IsFontaineLaffailleHom f)
    (hSD₁ : IsStronglyDivisible E₁) (hchar₁ : (E₁.primeBound : k) = 0) :
    IsStronglyDivisible (kerDividedFrobenius f hf) := by
  let DK := kerDividedFrobenius f hf
  have hDFK : IsDividedFrobenius DK := ⟨isAdmissible_comap hSD₁.1.1 (LinearMap.ker f.toLinearMap),
    hSD₁.1.2.1, fun i x h1 h2 ↦ Subtype.ext (hSD₁.1.2.2 i x.1 h1 h2)⟩
  let ΦK := gradedPhiSum DK hDFK hchar₁
  have hbij₁ := (bijective_gradedPhiSum_iff (τ' := τ') hSD₁.1 hchar₁).mpr hSD₁
  have hinjK : Function.Injective ΦK := fun q₁ q₂ hq ↦ funext fun r ↦ by
    have hr := congrFun (hbij₁.1 ((gradedPhiSum_ker_eq f hf hSD₁.1 hDFK hchar₁ q₁).symm.trans
      ((congrArg Subtype.val hq).trans (gradedPhiSum_ker_eq f hf hSD₁.1 hDFK hchar₁ q₂)))) r
    change kerGradedMap f hf r (q₁ r) = kerGradedMap f hf r (q₂ r) at hr
    rw [← sub_eq_zero, ← map_sub] at hr
    exact sub_eq_zero.mp (Quotient.inductionOn' (q₁ r - q₂ r)
      (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero (grSubmodule DK.toFiltered r.1)).mpr
        ((Submodule.Quotient.mk_eq_zero (grSubmodule E₁.toFiltered r.1)).mp hx)) hr)
  have hrn := (finrank_range_add_finrank_ker_semilin (τ' := τ') ΦK).trans (finrank_gradedPi hDFK.1)
  rw [LinearMap.ker_eq_bot.mpr hinjK, finrank_bot, add_zero] at hrn
  exact ⟨hDFK, (range_gradedPhiSum hDFK hchar₁) ▸ Submodule.eq_top_iff_finrank_eq.mpr hrn⟩
theorem isStrictFiltrationHom_of_stronglyDivisible [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    [RingHomInvPair τ τ'] (hSD₁ : IsStronglyDivisible E₁) (hSD₂ : IsStronglyDivisible E₂)
    (hchar₁ : (E₁.primeBound : k) = 0) (hchar₂ : (E₂.primeBound : k) = 0)
    {f : FontaineLaffailleHom E₁ E₂} (hf : IsFontaineLaffailleHom f) : IsStrictFiltrationHom f := by
  refine ⟨hf, fun j ↦ le_antisymm (fun _ ⟨x, hx, hfx⟩ ↦ ⟨hfx ▸ hf.1 j ⟨x, hx⟩ ▸
    (f.filMap j ⟨x, hx⟩).2, ⟨x, hfx⟩⟩) ?_⟩
  rintro y ⟨hy_fil, x₀, rfl⟩
  have hSDK := isStronglyDivisible_kerDividedFrobenius (τ' := τ') hf hSD₁ hchar₁
  have hbijK := (bijective_gradedPhiSum_iff (τ' := τ') hSDK.1 hchar₁).mpr hSDK
  have hbij₁ := (bijective_gradedPhiSum_iff (τ' := τ') hSD₁.1 hchar₁).mpr hSD₁
  have hstep : ∀ n : ℕ, E₁.toFiltered.minWeight + (n : ℤ) ≤ j →
      ∃ x ∈ E₁.toFiltered.fil (E₁.toFiltered.minWeight + (n : ℤ)),
        f.toLinearMap x = f.toLinearMap x₀ := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ ⟨x₀, by simp [hSD₁.1.1.2.2.1], rfl⟩
    | succ m ih =>
      intro hm1
      let i := E₁.toFiltered.minWeight + (m : ℤ)
      obtain ⟨x, hx, hfx⟩ := ih (by omega)
      have hfm_gr : f.filMap i ⟨x, hx⟩ ∈ grSubmodule E₂.toFiltered i := by
        change (f.filMap i ⟨x, hx⟩ : V₂) ∈ E₂.toFiltered.fil (i + 1)
        rw [hf.1 i ⟨x, hx⟩, hfx]
        exact fil_antitone hSD₂.1.1 (by omega) hy_fil
      rw [← ker_phi_eq_grSubmodule_of_stronglyDivisible (τ' := τ') hSD₂ hchar₂ i] at hfm_gr
      by_cases hiS : i ∈ Finset.Icc E₁.toFiltered.minWeight E₁.toFiltered.maxWeight
      · classical
        obtain ⟨q, hq⟩ := hbijK.2 ⟨E₁.phi i ⟨x, hx⟩, (hf.2 i ⟨x, hx⟩).trans hfm_gr⟩
        have hcomm := gradedPhiSum_ker_eq f hf hSD₁.1 hSDK.1 hchar₁ q
        have hq_eq := congrFun (hbij₁.1 (hcomm.symm.trans
          ((congrArg Subtype.val hq).trans (gradedPhiSum_single hSD₁.1 hchar₁ hiS ⟨x, hx⟩).symm)))
          ⟨i, hiS⟩
        dsimp only at hq_eq
        rw [Pi.single_eq_same] at hq_eq
        refine Quotient.inductionOn' (q ⟨i, hiS⟩) (fun zk hzk_eq ↦ ?_) hq_eq
        have hsub_gr : (⟨x, hx⟩ : E₁.toFiltered.fil i) - ⟨zk.1.1, zk.2⟩ ∈
            grSubmodule E₁.toFiltered i := (Submodule.Quotient.mk_eq_zero _).mp (by
          rw [Submodule.Quotient.mk_sub, ← hzk_eq]
          exact sub_self _)
        exact ⟨x - zk.1.1, (show E₁.toFiltered.minWeight + ((m + 1 : ℕ) : ℤ) = i + 1
          by omega) ▸ hsub_gr, by
            rw [map_sub, show f.toLinearMap zk.1.1 = 0 from zk.1.2, sub_zero, hfx]⟩
      · have hi_gt : E₁.toFiltered.maxWeight < i :=
          not_le.mp ((not_and_or.mp (Finset.mem_Icc.not.mp hiS)).resolve_left (by omega))
        have hbot_i := (fil_eq_top_and_bot_outside hSD₁.1.1 i).2 hi_gt
        have hx0 : x = 0 := (Submodule.mem_bot (R := k)).mp (by rwa [← hbot_i])
        exact ⟨0, Submodule.zero_mem _, by rw [map_zero, ← hfx, hx0, map_zero]⟩
  by_cases hj_le : j ≤ E₁.toFiltered.minWeight
  · exact ⟨x₀, ((fil_eq_top_and_bot_outside hSD₁.1.1 j).1 hj_le).symm ▸ Submodule.mem_top, rfl⟩
  · have hc := Int.natAbs_of_nonneg (by omega : 0 ≤ j - E₁.toFiltered.minWeight)
    obtain ⟨x, hx, hfx⟩ := hstep (j - E₁.toFiltered.minWeight).natAbs (by omega)
    exact ⟨x, (by omega : E₁.toFiltered.minWeight + ((j - E₁.toFiltered.minWeight).natAbs : ℤ) =
      j) ▸ hx, hfx⟩
end FieldStrictness
/-- Image divided Frobenius module `rangeDividedFrobenius f hstrict` on `range f.toLinearMap`. -/
def rangeDividedFrobenius (f : FontaineLaffailleHom D₁ D₂) (hstrict : IsStrictFiltrationHom f) :
    DividedFrobeniusModule R (LinearMap.range f.toLinearMap) σ where
  toFiltered :=
    { fil := fun i ↦ (D₂.toFiltered.fil i).comap (LinearMap.range f.toLinearMap).subtype,
      minWeight := D₂.toFiltered.minWeight, maxWeight := D₂.toFiltered.maxWeight }
  phi i :=
    { toFun := fun y ↦ ⟨D₂.phi i ⟨y.1.1, y.2⟩, by
        have hy_inf : y.1.1 ∈ D₂.toFiltered.fil i ⊓ LinearMap.range f.toLinearMap := ⟨y.2, y.1.2⟩
        rw [← hstrict.2 i] at hy_inf
        obtain ⟨x, hx, hfx⟩ := hy_inf
        exact ⟨D₁.phi i ⟨x, hx⟩, (hstrict.1.2 i ⟨x, hx⟩).trans
          (congrArg (D₂.phi i) (Subtype.ext ((hstrict.1.1 i ⟨x, hx⟩).trans hfx)))⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (D₂.phi i) ⟨y₁.1.1, y₁.2⟩ ⟨y₂.1.1, y₂.2⟩)
      map_smul' := fun r y ↦ Subtype.ext ((D₂.phi i).map_smulₛₗ r ⟨y.1.1, y.2⟩) }
  primeBound := D₂.primeBound
theorem isStronglyDivisible_rangeDividedFrobenius [RingHomSurjective σ]
    {f : FontaineLaffailleHom D₁ D₂} (hstrict : IsStrictFiltrationHom f)
    (hSD₁ : IsStronglyDivisible D₁) (hDF₂ : IsDividedFrobenius D₂) :
    IsStronglyDivisible (rangeDividedFrobenius f hstrict) := by
  let DR := rangeDividedFrobenius f hstrict
  have hDFR : IsDividedFrobenius DR := ⟨isAdmissible_comap hDF₂.1 (LinearMap.range f.toLinearMap),
    hDF₂.2.1, fun i y h1 h2 ↦ Subtype.ext (hDF₂.2.2 i y.1 h1 h2)⟩
  refine ⟨hDFR, eq_top_iff.mpr fun ⟨_, ⟨x, rfl⟩⟩ _ ↦ ?_⟩
  have hmap_le : phiImageSup D₁ ≤ (phiImageSup DR).comap f.toLinearMap.rangeRestrict :=
    Finset.sup_le fun i _ ↦ by
      rintro _ ⟨x₁, rfl⟩
      have hmem : f.toLinearMap x₁ ∈ D₂.toFiltered.fil i := by
        rw [← hstrict.1.1 i x₁]
        exact (f.filMap i x₁).2
      exact range_phi_le_phiImageSup hDFR i ⟨⟨⟨f.toLinearMap x₁, ⟨x₁, rfl⟩⟩, hmem⟩, Subtype.ext
        ((congrArg (D₂.phi i) (Subtype.ext (hstrict.1.1 i x₁).symm)).trans (hstrict.1.2 i x₁).symm)⟩
  exact hmap_le (hSD₁.2.symm ▸ Submodule.mem_top)
/-- Tate twist `D(r)` of a divided Frobenius module in `[minWeight - r, maxWeight - r]`. -/
def twistDividedFrobenius (D : DividedFrobeniusModule R M σ) (r : ℤ) :
    DividedFrobeniusModule R M σ :=
  { toFiltered := shiftFiltered D.toFiltered r, phi := fun i ↦ D.phi (i + r),
    primeBound := D.primeBound }
theorem isShortStronglyDivisible_twist [RingHomSurjective σ] {D : DividedFrobeniusModule R M σ}
    (hD : IsShortStronglyDivisible D) (r : ℤ) :
    IsShortStronglyDivisible (twistDividedFrobenius D r) := by
  have hDF_tw : IsDividedFrobenius (twistDividedFrobenius D r) := by
    refine ⟨(isShortFiltered_shiftFiltered hD.2 r).1, hD.1.1.2.1, fun i x h1 h2 ↦ ?_⟩
    have heq : i + 1 + r = (i + r) + 1 := by ring
    have h2' : x ∈ D.toFiltered.fil ((i + r) + 1) := heq ▸ h2
    exact (hD.1.1.2.2 (i + r) x h1 h2').trans
      (congrArg ((D.primeBound : R) • ·) (phi_congr_idx D heq.symm x h2' h2))
  refine ⟨⟨hDF_tw, eq_top_iff.mpr (hD.1.2 ▸ Finset.sup_le fun j _ ↦ ?_)⟩,
    isShortFiltered_shiftFiltered hD.2 r⟩
  rintro _ ⟨x, rfl⟩
  have hj : (j - r) + r = j := sub_add_cancel j r
  have hx' : (x : M) ∈ (twistDividedFrobenius D r).toFiltered.fil (j - r) := by
    simp [twistDividedFrobenius, shiftFiltered, hj]
  exact range_phi_le_phiImageSup hDF_tw (j - r) ⟨⟨x.1, hx'⟩, phi_congr_idx D hj x.1 hx' x.2⟩
/-- Direct sum `prodDividedFrobenius E₁ E₂` of two divided Frobenius modules. -/
def prodDividedFrobenius (E₁ : DividedFrobeniusModule R M₁ σ)
    (E₂ : DividedFrobeniusModule R M₂ σ) : DividedFrobeniusModule R (M₁ × M₂) σ where
  toFiltered := prodFiltered E₁.toFiltered E₂.toFiltered
  phi i :=
    { toFun := fun x ↦ (E₁.phi i ⟨x.1.1, x.2.1⟩, E₂.phi i ⟨x.1.2, x.2.2⟩)
      map_add' := fun x y ↦ Prod.ext (map_add (E₁.phi i) ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩)
        (map_add (E₂.phi i) ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
      map_smul' := fun r x ↦ Prod.ext ((E₁.phi i).map_smulₛₗ r ⟨x.1.1, x.2.1⟩)
        ((E₂.phi i).map_smulₛₗ r ⟨x.1.2, x.2.2⟩) }
  primeBound := E₁.primeBound
theorem isShortStronglyDivisible_prod [RingHomSurjective σ] (h₁ : IsShortStronglyDivisible D₁)
    (h₂ : IsShortStronglyDivisible D₂) (hl : D₁.primeBound = D₂.primeBound)
    (hspread : max D₁.toFiltered.maxWeight D₂.toFiltered.maxWeight -
      min D₁.toFiltered.minWeight D₂.toFiltered.minWeight ≤ (D₁.primeBound : ℤ) - 2) :
    IsShortStronglyDivisible (prodDividedFrobenius D₁ D₂) := by
  have hSF := isShortFiltered_prodFiltered h₁.2 (hl ▸ h₂.2) hspread
  have hDF : IsDividedFrobenius (prodDividedFrobenius D₁ D₂) := ⟨hSF.1, h₁.1.1.2.1,
    fun i x hx1 hx2 ↦ Prod.ext (h₁.1.1.2.2 i x.1 hx1.1 hx2.1) (by
      change D₂.phi i ⟨x.2, hx1.2⟩ = (D₁.primeBound : R) • D₂.phi (i + 1) ⟨x.2, hx2.2⟩
      exact hl ▸ h₂.1.1.2.2 i x.2 hx1.2 hx2.2)⟩
  refine ⟨⟨hDF, eq_top_iff.mpr fun ⟨y₁, y₂⟩ _ ↦ ?_⟩, hSF⟩
  let U := phiImageSup (prodDividedFrobenius D₁ D₂)
  have hleft : phiImageSup D₁ ≤ U.comap (LinearMap.inl R M₁ M₂) := Finset.sup_le fun i _ ↦ by
    rintro _ ⟨x₁, rfl⟩
    exact range_phi_le_phiImageSup hDF i
      ⟨⟨(x₁.1, 0), ⟨x₁.2, Submodule.zero_mem _⟩⟩, Prod.ext rfl (map_zero (D₂.phi i))⟩
  have hright : phiImageSup D₂ ≤ U.comap (LinearMap.inr R M₁ M₂) := Finset.sup_le fun i _ ↦ by
    rintro _ ⟨x₂, rfl⟩
    exact range_phi_le_phiImageSup hDF i
      ⟨⟨(0, x₂.1), ⟨Submodule.zero_mem _, x₂.2⟩⟩, Prod.ext (map_zero (D₁.phi i)) rfl⟩
  rw [show (y₁, y₂) = (y₁, (0 : M₂)) + ((0 : M₁), y₂) by simp]
  exact Submodule.add_mem _ (hleft (h₁.1.2.symm ▸ Submodule.mem_top))
    (hright (h₂.1.2.symm ▸ Submodule.mem_top))
theorem isStronglyDivisible_of_exact_fil [RingHomSurjective σ]
    {D' : DividedFrobeniusModule R M' σ} {D : DividedFrobeniusModule R M σ}
    {D'' : DividedFrobeniusModule R M'' σ} (hDF : IsDividedFrobenius D)
    (hSD' : IsStronglyDivisible D') (hSD'' : IsStronglyDivisible D'')
    {f : FontaineLaffailleHom D' D} {g : FontaineLaffailleHom D D''} (hf : IsFontaineLaffailleHom f)
    (hg : IsFontaineLaffailleHom g) (hexact : Function.Exact f.toLinearMap g.toLinearMap)
    (hsurj_fil : ∀ i : ℤ, Function.Surjective (g.filMap i)) : IsStronglyDivisible D := by
  refine ⟨hDF, eq_top_iff.mpr fun m _ ↦ ?_⟩
  have hlift : phiImageSup D'' ≤ (phiImageSup D).map g.toLinearMap := Finset.sup_le fun i _ ↦ by
    rintro _ ⟨y'', rfl⟩
    obtain ⟨y, hy⟩ := hsurj_fil i y''
    exact ⟨D.phi i y, range_phi_le_phiImageSup hDF i ⟨y, rfl⟩, hy ▸ hg.2 i y⟩
  obtain ⟨w, hw, hgw⟩ := hlift (hSD''.2.symm ▸ Submodule.mem_top : g.toLinearMap m ∈ _)
  obtain ⟨m', hm'⟩ := (hexact (m - w)).mp (by rw [map_sub, hgw, sub_self])
  have hpush : phiImageSup D' ≤ (phiImageSup D).comap f.toLinearMap := Finset.sup_le fun i _ ↦ by
    rintro _ ⟨x', rfl⟩
    change f.toLinearMap (D'.phi i x') ∈ phiImageSup D
    rw [hf.2 i x']
    exact range_phi_le_phiImageSup hDF i ⟨f.filMap i x', rfl⟩
  rw [show m = w + f.toLinearMap m' by rw [hm', add_sub_cancel]]
  exact Submodule.add_mem _ hw (hpush (hSD'.2.symm ▸ Submodule.mem_top))
end StrictnessAndAbelian
/-! ### 4. Extension Complex, Euler-Poincare Formula, and Tame Crystalline Realization -/
section ExtensionAndRealization
variable {R₀ R M₁ M₂ : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup M₂] [Module R₀ M₂] [Module R M₂] [IsScalarTower R₀ R M₂]
  [SMulCommClass R R₀ M₂] {σ σ' : R →+* R}
  {D₁ : DividedFrobeniusModule R M₁ σ} {D₂ : DividedFrobeniusModule R M₂ σ}
/-- Submodule `Fil⁰ Hom_R(M₁, M₂)` of filtration-preserving `R`-linear maps `M₁ →ₗ[R] M₂`. -/
def homFilZero (F₁ : FilteredModule R M₁) (F₂ : FilteredModule R M₂) :
    Submodule R (M₁ →ₗ[R] M₂) where
  carrier := {u : M₁ →ₗ[R] M₂ | ∀ (i : ℤ) (x : M₁), x ∈ F₁.fil i → u x ∈ F₂.fil i}
  add_mem' := fun {_ _} hu hv i x hx ↦ Submodule.add_mem _ (hu i x hx) (hv i x hx)
  zero_mem' := fun _ _ _ ↦ Submodule.zero_mem _
  smul_mem' := fun c {_} hu i x hx ↦ Submodule.smul_mem _ c (hu i x hx)
/-- Canonical `FontaineLaffailleHom` induced by `u : homFilZero D₁.toFiltered D₂.toFiltered`. -/
def mkHomOfFilZero (u : homFilZero D₁.toFiltered D₂.toFiltered) : FontaineLaffailleHom D₁ D₂ :=
  { toLinearMap := u.1, filMap := fun i ↦ (u.1.domRestrict _).codRestrict _ fun x ↦ u.2 i x.1 x.2 }
private theorem linear_comp_phi_of_proj (hD₁ : IsDividedFrobenius D₁) (hD₂ : IsDividedFrobenius D₂)
    (hl : D₁.primeBound = D₂.primeBound) (proj : ∀ i : ℤ, M₁ →ₗ[R] D₁.toFiltered.fil i)
    (hdecomp : ∀ (j : ℤ) (x : D₁.toFiltered.fil j),
      ∑ i ∈ Finset.Icc (max D₁.toFiltered.minWeight j) D₁.toFiltered.maxWeight,
        ((proj i x.1 : D₁.toFiltered.fil i) : M₁) = x.1)
    (u : homFilZero D₁.toFiltered D₂.toFiltered) (L : M₁ →ₗ[R] M₂)
    (hpiece : ∀ i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight, ∀ z : M₁,
      L (D₁.phi i (proj i z)) = D₂.phi i ((mkHomOfFilZero u).filMap i (proj i z)))
    (j : ℤ) (x : D₁.toFiltered.fil j) :
    L (D₁.phi j x) = D₂.phi j ((mkHomOfFilZero u).filMap j x) := by
  let Sj := Finset.Icc (max D₁.toFiltered.minWeight j) D₁.toFiltered.maxWeight
  let term : {i // i ∈ Sj} → D₁.toFiltered.fil j := fun r ↦ ⟨(proj r.1 x.1 : M₁),
    fil_antitone hD₁.1 (le_trans (le_max_right _ _) (Finset.mem_Icc.mp r.2).1) (proj r.1 x.1).2⟩
  have hx_sum : x = ∑ r ∈ Sj.attach, term r := Subtype.ext (by
    rw [Submodule.coe_sum, Finset.sum_attach Sj (fun i ↦ (proj i x.1 : M₁))]
    exact (hdecomp j x).symm)
  rw [hx_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrS : r.1 ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight := Finset.mem_Icc.mpr
    ⟨le_trans (le_max_left _ _) (Finset.mem_Icc.mp r.2).1, (Finset.mem_Icc.mp r.2).2⟩
  let d : ℕ := (r.1 - j).natAbs
  have hc : (d : ℤ) = r.1 - j :=
    Int.natAbs_of_nonneg (sub_nonneg.mpr (le_trans (le_max_right _ _) (Finset.mem_Icc.mp r.2).1))
  have hd : j + (d : ℤ) = r.1 := by omega
  let px := (proj r.1 x.1 : M₁)
  have hm1 : px ∈ D₁.toFiltered.fil (j + (d : ℤ)) := hd.symm ▸ (proj r.1 x.1).2
  have hm2_r : u.1 px ∈ D₂.toFiltered.fil r.1 := u.2 r.1 px (proj r.1 x.1).2
  have hm2 : u.1 px ∈ D₂.toFiltered.fil (j + (d : ℤ)) := hd.symm ▸ hm2_r
  rw [phi_eq_pow_smul hD₁ j d px (term r).2 hm1, phi_congr_idx D₁ hd px hm1 (proj r.1 x.1).2,
    LinearMap.map_smul, hpiece r.1 hrS x.1, hl]
  change (D₂.primeBound : R) ^ d • D₂.phi r.1 ⟨u.1 px, hm2_r⟩ =
    D₂.phi j ⟨u.1 px, u.2 j _ (term r).2⟩
  rw [phi_eq_pow_smul hD₂ j d (u.1 px) (u.2 j _ (term r).2) hm2, phi_congr_idx D₂ hd _ hm2 hm2_r]
/-- Two-term Herr-Fontaine-Laffaille extension complex over a Frobenius-fixed base ring `S₀`. -/
structure ExtensionComplex (S₀ S N₁ N₂ : Type*) [CommRing S₀] [CommRing S] [Algebra S₀ S]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S₀ N₂] [Module S N₂]
    [IsScalarTower S₀ S N₂] [SMulCommClass S S₀ N₂] (τ τ' : S →+* S)
    (E₁ : DividedFrobeniusModule S N₁ τ) (E₂ : DividedFrobeniusModule S N₂ τ) where
  /-- Orthogonal weight-piece projections `proj i : N₁ →ₗ[S] Fil^i N₁` splitting `E₁`. -/
  proj : ∀ i : ℤ, N₁ →ₗ[S] E₁.toFiltered.fil i
  /-- Inverse `τ'`-semilinear map of the summed divided Frobenius on `N₁`. -/
  invSumPhi : N₁ →ₛₗ[τ'] N₁
  /-- Two-term Herr differential `1 - Φ : Fil⁰ Hom_S(N₁, N₂) →ₗ[S₀] Hom_S(N₁, N₂)`. -/
  herrMap : homFilZero E₁.toFiltered E₂.toFiltered →ₗ[S₀] (N₁ →ₗ[S] N₂)
@[scoped ext] theorem extensionComplex_ext {C₁ C₂ : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂}
    (hproj : C₁.proj = C₂.proj) (hinv : C₁.invSumPhi = C₂.invSumPhi)
    (hherr : C₁.herrMap = C₂.herrMap) : C₁ = C₂ :=
  match C₁, C₂, hproj, hinv, hherr with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Summed divided Frobenius operator `∑_{i ∈ [a₁, b₁]} φ_{1,i} ∘ proj_i : M₁ →ₛₗ[σ] M₁`. -/
def summedPhi (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) : M₁ →ₛₗ[σ] M₁ :=
  ∑ i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight, (D₁.phi i).comp (C.proj i)
/-- Frobenius-twisted operator `Φ(u) : M₁ →ₗ[R] M₂` on `u : Fil⁰ Hom_R(M₁, M₂)`. -/
def frobTwistedHom [RingHomInvPair σ σ'] (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂)
    (u : homFilZero D₁.toFiltered D₂.toFiltered) : M₁ →ₗ[R] M₂ :=
  (∑ i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight,
    (D₂.phi i).comp (((mkHomOfFilZero u).filMap i).comp (C.proj i))).comp C.invSumPhi
/-- Law predicate that `C` is an adapted Fontaine-Laffaille extension complex. -/
def IsAdaptedExtensionComplex [RingHomInvPair σ σ']
    (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) : Prop :=
  (∀ (j : ℤ) (x : D₁.toFiltered.fil j),
      ∑ i ∈ Finset.Icc (max D₁.toFiltered.minWeight j) D₁.toFiltered.maxWeight,
        ((C.proj i x.1 : D₁.toFiltered.fil i) : M₁) = x.1) ∧
    (∀ (i k : ℤ), i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight →
      ∀ x : M₁, (C.proj k (C.proj i x : M₁) : M₁) = if k = i then (C.proj i x : M₁) else 0) ∧
    (∀ x y : M₁, summedPhi C x = y ↔ x = C.invSumPhi y) ∧
    (∀ u : homFilZero D₁.toFiltered D₂.toFiltered, C.herrMap u = u.1 - frobTwistedHom C u)
theorem summedPhi_invSumPhi_inverse [RingHomInvPair σ σ']
    {C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂} (hC : IsAdaptedExtensionComplex C) :
    Function.LeftInverse C.invSumPhi (summedPhi C) ∧
      Function.RightInverse C.invSumPhi (summedPhi C) :=
  ⟨fun x ↦ ((hC.2.2.1 x (summedPhi C x)).mp rfl).symm,
    fun y ↦ (hC.2.2.1 (C.invSumPhi y) y).mpr rfl⟩
section AdaptedHelpers
variable [RingHomInvPair σ σ'] {C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂}
private theorem proj_idem (hC : IsAdaptedExtensionComplex C) {i : ℤ}
    (hi : i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight) (z : M₁) :
    C.proj i (C.proj i z : M₁) = C.proj i z := Subtype.ext (by simpa using hC.2.1 i i hi z)
private theorem proj_orth (hC : IsAdaptedExtensionComplex C) {i k : ℤ}
    (hi : i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight) (hki : k ≠ i) (z : M₁) :
    C.proj k (C.proj i z : M₁) = 0 := Subtype.ext (by simpa [hki] using hC.2.1 i k hi z)
private theorem summedPhi_proj_eq (hC : IsAdaptedExtensionComplex C) {i : ℤ}
    (hi : i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight) (z : M₁) :
    summedPhi C (C.proj i z : M₁) = D₁.phi i (C.proj i z) := by
  simp only [summedPhi, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [proj_orth hC hi hki z, map_zero])
    (fun hi' ↦ False.elim (hi' hi)), proj_idem hC hi z]
theorem frobTwistedHom_apply_phi (hC : IsAdaptedExtensionComplex C) (hD₁ : IsDividedFrobenius D₁)
    (hD₂ : IsDividedFrobenius D₂) (hl : D₁.primeBound = D₂.primeBound)
    (u : homFilZero D₁.toFiltered D₂.toFiltered) (j : ℤ) (x : D₁.toFiltered.fil j) :
    frobTwistedHom C u (D₁.phi j x) = D₂.phi j ((mkHomOfFilZero u).filMap j x) := by
  refine linear_comp_phi_of_proj hD₁ hD₂ hl C.proj hC.1 u (frobTwistedHom C u)
    (fun i hi z ↦ ?_) j x
  rw [← summedPhi_proj_eq hC hi z]
  simp only [frobTwistedHom, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  rw [(summedPhi_invSumPhi_inverse hC).1, Finset.sum_eq_single i
    (fun k _ hki ↦ by rw [proj_orth hC hi hki z, map_zero, map_zero])
    (fun hi' ↦ False.elim (hi' hi)), proj_idem hC hi z]
end AdaptedHelpers
/-- `R₀`-submodule `Hom_FL(D₁, D₂) := ker(C.herrMap)` of Fontaine-Laffaille morphisms. -/
def homFL (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) :
    Submodule R₀ (homFilZero D₁.toFiltered D₂.toFiltered) := LinearMap.ker C.herrMap
/-- `R₀`-module `Ext¹_FL(D₁, D₂) := Hom_R(M₁, M₂) ⧸ range(C.herrMap)` classifying extensions. -/
def extOneFL (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) : Type _ :=
  (M₁ →ₗ[R] M₂) ⧸ LinearMap.range C.herrMap
/-- Additive group structure on `extOneFL C`. -/
scoped instance instAddCommGroupExtOneFL (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) :
    AddCommGroup (extOneFL C) := Submodule.Quotient.addCommGroup (LinearMap.range C.herrMap)
/-- `R₀`-module structure on `extOneFL C`. -/
scoped instance instModuleExtOneFL (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) :
    Module R₀ (extOneFL C) := Submodule.Quotient.module (LinearMap.range C.herrMap)
theorem mem_homFL_iff_isFontaineLaffailleHom [RingHomInvPair σ σ']
    {C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂} (hC : IsAdaptedExtensionComplex C)
    (hD₁ : IsDividedFrobenius D₁) (hD₂ : IsDividedFrobenius D₂)
    (hl : D₁.primeBound = D₂.primeBound) (u : homFilZero D₁.toFiltered D₂.toFiltered) :
    u ∈ homFL C ↔ IsFontaineLaffailleHom (mkHomOfFilZero u) := by
  refine ⟨fun hu ↦ ⟨fun _ _ ↦ rfl, fun j x ↦ ?_⟩, fun hu ↦ ?_⟩
  · have hu_eq : u.1 = frobTwistedHom C u := sub_eq_zero.mp ((hC.2.2.2 u).symm.trans hu)
    exact (LinearMap.congr_fun hu_eq (D₁.phi j x)).trans
      (frobTwistedHom_apply_phi hC hD₁ hD₂ hl u j x)
  · change C.herrMap u = 0
    rw [hC.2.2.2 u, sub_eq_zero]
    refine LinearMap.ext fun y ↦ ?_
    conv_lhs => rw [← (summedPhi_invSumPhi_inverse hC).2 y]
    simp only [summedPhi, frobTwistedHom, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hu.2 i (C.proj i (C.invSumPhi y))
/-- Off-diagonal divided Frobenius extension `0 → E₂ → E_c → E₁ → 0` parameterized by `c`. -/
def extensionOfCocycle (E₁ : DividedFrobeniusModule R M₁ σ) (E₂ : DividedFrobeniusModule R M₂ σ)
    (c : M₁ →ₗ[R] M₂) : DividedFrobeniusModule R (M₂ × M₁) σ where
  toFiltered := prodFiltered E₂.toFiltered E₁.toFiltered
  phi i :=
    let p₂ : (prodFiltered E₂.toFiltered E₁.toFiltered).fil i →ₗ[R] E₂.toFiltered.fil i :=
      ((LinearMap.fst R M₂ M₁).domRestrict _).codRestrict _ fun x ↦ x.2.1
    let p₁ : (prodFiltered E₂.toFiltered E₁.toFiltered).fil i →ₗ[R] E₁.toFiltered.fil i :=
      ((LinearMap.snd R M₂ M₁).domRestrict _).codRestrict _ fun x ↦ x.2.2
    let q₂ := (E₂.phi i).comp p₂
    let q₁ := (E₁.phi i).comp p₁
    { toFun := fun x ↦ (q₂ x + c (q₁ x), q₁ x)
      map_add' := fun x y ↦ Prod.ext (by
        change q₂ (x + y) + c (q₁ (x + y)) = (q₂ x + c (q₁ x)) + (q₂ y + c (q₁ y))
        rw [map_add q₂, map_add q₁, map_add]
        abel) (map_add q₁ x y)
      map_smul' := fun r x ↦ Prod.ext (by
        change q₂ (r • x) + c (q₁ (r • x)) = σ r • (q₂ x + c (q₁ x))
        rw [q₂.map_smulₛₗ, q₁.map_smulₛₗ, c.map_smul, smul_add]) (q₁.map_smulₛₗ r x) }
  primeBound := E₁.primeBound
/-- Canonical Fontaine-Laffaille inclusion `E₂ → extensionOfCocycle E₁ E₂ c`. -/
def extensionInlHom (E₁ : DividedFrobeniusModule R M₁ σ) (E₂ : DividedFrobeniusModule R M₂ σ)
    (c : M₁ →ₗ[R] M₂) : FontaineLaffailleHom E₂ (extensionOfCocycle E₁ E₂ c) where
  toLinearMap := LinearMap.inl R M₂ M₁
  filMap i := ((LinearMap.inl R M₂ M₁).domRestrict _).codRestrict
    ((extensionOfCocycle E₁ E₂ c).toFiltered.fil i) fun x ↦ ⟨x.2, Submodule.zero_mem _⟩
/-- Canonical Fontaine-Laffaille projection `extensionOfCocycle E₁ E₂ c → E₁`. -/
def extensionSndHom (E₁ : DividedFrobeniusModule R M₁ σ) (E₂ : DividedFrobeniusModule R M₂ σ)
    (c : M₁ →ₗ[R] M₂) : FontaineLaffailleHom (extensionOfCocycle E₁ E₂ c) E₁ where
  toLinearMap := LinearMap.snd R M₂ M₁
  filMap _ := ((LinearMap.snd R M₂ M₁).domRestrict _).codRestrict _ fun x ↦ x.2.2
theorem extensionOfCocycle_exact_and_short [RingHomSurjective σ]
    (h₁ : IsShortStronglyDivisible D₁) (h₂ : IsShortStronglyDivisible D₂)
    (hl : D₁.primeBound = D₂.primeBound)
    (hspread : max D₂.toFiltered.maxWeight D₁.toFiltered.maxWeight -
      min D₂.toFiltered.minWeight D₁.toFiltered.minWeight ≤ (D₁.primeBound : ℤ) - 2)
    (c : M₁ →ₗ[R] M₂) : IsFontaineLaffailleHom (extensionInlHom D₁ D₂ c) ∧
      IsFontaineLaffailleHom (extensionSndHom D₁ D₂ c) ∧
      Function.Exact (extensionInlHom D₁ D₂ c).toLinearMap (extensionSndHom D₁ D₂ c).toLinearMap ∧
      IsShortStronglyDivisible (extensionOfCocycle D₁ D₂ c) := by
  have hinl : IsFontaineLaffailleHom (extensionInlHom D₁ D₂ c) := ⟨fun _ _ ↦ rfl,
    fun i x ↦ Prod.ext (by
      change D₂.phi i x = D₂.phi i x + c (D₁.phi i 0)
      rw [map_zero, map_zero, add_zero]) (map_zero (D₁.phi i)).symm⟩
  have hsnd : IsFontaineLaffailleHom (extensionSndHom D₁ D₂ c) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hexact : Function.Exact (extensionInlHom D₁ D₂ c).toLinearMap
      (extensionSndHom D₁ D₂ c).toLinearMap := fun ⟨y₂, y₁⟩ ↦
    ⟨fun hy₁ ↦ ⟨y₂, Prod.ext rfl hy₁.symm⟩, fun ⟨_, hz⟩ ↦ (Prod.ext_iff.mp hz).2.symm⟩
  have hSF := isShortFiltered_prodFiltered (hl ▸ h₂.2) h₁.2 hspread
  have hDFE : IsDividedFrobenius (extensionOfCocycle D₁ D₂ c) := ⟨hSF.1, h₁.1.1.2.1,
    fun i x hx1 hx2 ↦ Prod.ext (by
      change D₂.phi i ⟨x.1, hx1.1⟩ + c (D₁.phi i ⟨x.2, hx1.2⟩) =
        (D₁.primeBound : R) • (D₂.phi (i + 1) ⟨x.1, hx2.1⟩ + c (D₁.phi (i + 1) ⟨x.2, hx2.2⟩))
      rw [h₁.1.1.2.2 i x.2 hx1.2 hx2.2, c.map_smul, smul_add, hl, h₂.1.1.2.2 i x.1 hx1.1 hx2.1])
      (h₁.1.1.2.2 i x.2 hx1.2 hx2.2)⟩
  exact ⟨hinl, hsnd, hexact, ⟨isStronglyDivisible_of_exact_fil hDFE h₂.1 h₁.1 hinl hsnd hexact
    (fun _ x₁ ↦ ⟨⟨(0, x₁.1), ⟨Submodule.zero_mem _, x₁.2⟩⟩, rfl⟩), hSF⟩⟩
theorem extensionOfCocycle_splits_iff_mem_range [RingHomInvPair σ σ']
    {C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂} (hC : IsAdaptedExtensionComplex C)
    (hD₁ : IsDividedFrobenius D₁) (hD₂ : IsDividedFrobenius D₂)
    (hl : D₁.primeBound = D₂.primeBound) (c : M₁ →ₗ[R] M₂) :
    (∃ s : FontaineLaffailleHom D₁ (extensionOfCocycle D₁ D₂ c), IsFontaineLaffailleHom s ∧
      (extensionSndHom D₁ D₂ c).toLinearMap.comp s.toLinearMap = LinearMap.id) ↔
      c ∈ LinearMap.range C.herrMap := by
  have hrinv := (summedPhi_invSumPhi_inverse hC).2
  refine ⟨fun ⟨s, hs, hsec⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let u : homFilZero D₁.toFiltered D₂.toFiltered := ⟨(LinearMap.fst R M₂ M₁).comp s.toLinearMap,
      fun i x hx ↦ by
        rw [LinearMap.comp_apply, LinearMap.fst_apply, ← congrArg Prod.fst (hs.1 i ⟨x, hx⟩)]
        exact (s.filMap i ⟨x, hx⟩).2.1⟩
    refine ⟨u, (hC.2.2.2 u).trans (LinearMap.ext fun y ↦ ?_)⟩
    have hu_sum : u.1 y = ∑ i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight,
        u.1 (D₁.phi i (C.proj i (C.invSumPhi y))) := by
      conv_lhs => rw [← hrinv y]
      simp only [summedPhi, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
    conv_rhs => rw [← hrinv y]
    simp only [LinearMap.sub_apply, frobTwistedHom, summedPhi, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply]
    rw [hu_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let xi := C.proj i (C.invSumPhi y)
    have hs_phi := congrArg Prod.fst (hs.2 i xi)
    change (s.toLinearMap (D₁.phi i xi)).1 = D₂.phi i ⟨(s.filMap i xi).1.1, (s.filMap i xi).2.1⟩ +
      c (D₁.phi i ⟨(s.filMap i xi).1.2, (s.filMap i xi).2.2⟩) at hs_phi
    rw [show (⟨(s.filMap i xi).1.1, (s.filMap i xi).2.1⟩ : D₂.toFiltered.fil i) =
        (mkHomOfFilZero u).filMap i xi from Subtype.ext (congrArg Prod.fst (hs.1 i xi)),
      show (⟨(s.filMap i xi).1.2, (s.filMap i xi).2.2⟩ : D₁.toFiltered.fil i) = xi from
        Subtype.ext ((congrArg Prod.snd (hs.1 i xi)).trans (LinearMap.congr_fun hsec xi.1))]
      at hs_phi
    exact sub_eq_iff_eq_add'.mpr hs_phi
  · subst hu
    let s : FontaineLaffailleHom D₁ (extensionOfCocycle D₁ D₂ (C.herrMap u)) :=
      { toLinearMap := (LinearMap.inl R M₂ M₁).comp u.1 + LinearMap.inr R M₂ M₁
        filMap := fun i ↦
          { toFun := fun x ↦ ⟨(u.1 x.1, x.1), ⟨u.2 i x.1 x.2, x.2⟩⟩
            map_add' := fun x y ↦ Subtype.ext (Prod.ext (map_add u.1 x.1 y.1) rfl)
            map_smul' := fun r x ↦ Subtype.ext (Prod.ext (u.1.map_smul r x.1) rfl) } }
    refine ⟨s, ⟨fun _ _ ↦ Prod.ext (add_zero _).symm (zero_add _).symm,
      fun j x ↦ Prod.ext ?_ (zero_add (D₁.phi j x))⟩,
      LinearMap.ext fun _ ↦ by simp [s, extensionSndHom]⟩
    change u.1 (D₁.phi j x) + 0 =
      D₂.phi j ((mkHomOfFilZero u).filMap j x) + C.herrMap u (D₁.phi j x)
    rw [add_zero, hC.2.2.2 u, LinearMap.sub_apply, frobTwistedHom_apply_phi hC hD₁ hD₂ hl u j x]
    abel
theorem euler_poincare_extOneFL {k₀ k V₁ V₂ : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    [FiniteDimensional k₀ k] [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k₀ V₂] [Module k V₂] [IsScalarTower k₀ k V₂] [SMulCommClass k k₀ V₂]
    [FiniteDimensional k V₂] {τ τ' : k →+* k} {E₁ : DividedFrobeniusModule k V₁ τ}
    {E₂ : DividedFrobeniusModule k V₂ τ} (C : ExtensionComplex k₀ k V₁ V₂ τ τ' E₁ E₂) :
    (finrank k₀ (extOneFL C) : ℤ) - (finrank k₀ (homFL C) : ℤ) = (finrank k₀ k : ℤ) *
      (finrank k ((V₁ →ₗ[k] V₂) ⧸ homFilZero E₁.toFiltered E₂.toFiltered) : ℤ) := by
  have _ : FiniteDimensional k₀ (V₁ →ₗ[k] V₂) := FiniteDimensional.trans k₀ k (V₁ →ₗ[k] V₂)
  have _ := FiniteDimensional.trans k₀ k (homFilZero E₁.toFiltered E₂.toFiltered)
  have hrn := LinearMap.finrank_range_add_finrank_ker C.herrMap
  have hqc := Submodule.finrank_quotient_add_finrank (LinearMap.range C.herrMap)
  change finrank k₀ (extOneFL C) + finrank k₀ (LinearMap.range C.herrMap) = _ at hqc
  change finrank k₀ (LinearMap.range C.herrMap) + finrank k₀ (homFL C) = _ at hrn
  rw [show (finrank k₀ (extOneFL C) : ℤ) - (finrank k₀ (homFL C) : ℤ) =
    (finrank k₀ (V₁ →ₗ[k] V₂) : ℤ) - (finrank k₀ (homFilZero E₁.toFiltered E₂.toFiltered) : ℤ)
    by omega, ← finrank_mul_finrank k₀ k (V₁ →ₗ[k] V₂),
    ← finrank_mul_finrank k₀ k (homFilZero E₁.toFiltered E₂.toFiltered),
    ← Submodule.finrank_quotient_add_finrank (homFilZero E₁.toFiltered E₂.toFiltered)]
  push_cast
  ring
theorem finrank_extOneFL_tate_asymmetry {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    [FiniteDimensional k₀ k] [SMulCommClass k k₀ k] {τ τ' : k →+* k}
    {E₁ E₂ : DividedFrobeniusModule k k τ} (C : ExtensionComplex k₀ k k k τ τ' E₁ E₂) :
    (homFilZero E₁.toFiltered E₂.toFiltered = ⊥ → finrank k₀ (extOneFL C) = finrank k₀ k) ∧
      (homFilZero E₁.toFiltered E₂.toFiltered = ⊤ → homFL C = ⊥ → finrank k₀ (extOneFL C) = 0) := by
  let eHom : (k →ₗ[k] k) ≃ₗ[k] k :=
    { toFun := fun u ↦ u 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun c ↦ LinearMap.mulRight k c, right_inv := fun c ↦ one_mul c,
      left_inv := fun u ↦ LinearMap.ext fun x ↦ by simpa [mul_one] using (u.map_smul x 1).symm }
  have hrk_hom : finrank k (k →ₗ[k] k) = 1 := eHom.finrank_eq.trans (finrank_self k)
  have hep := euler_poincare_extOneFL C
  have hq := Submodule.finrank_quotient_add_finrank (homFilZero E₁.toFiltered E₂.toFiltered)
  refine ⟨fun hbot ↦ ?_, fun htop hker ↦ ?_⟩
  · have hsub : Subsingleton (homFL C) := ⟨fun x y ↦ Subtype.ext (Subtype.ext
      (((Submodule.mem_bot (R := k)).mp ((SetLike.ext_iff.mp hbot x.1.1).mp x.1.2)).trans
        ((Submodule.mem_bot (R := k)).mp ((SetLike.ext_iff.mp hbot y.1.1).mp y.1.2)).symm))⟩
    rw [hbot, finrank_bot, hrk_hom] at hq
    rw [show finrank k₀ (homFL C) = 0 from finrank_zero_of_subsingleton, hbot,
      show finrank k ((k →ₗ[k] k) ⧸ (⊥ : Submodule k (k →ₗ[k] k))) = 1 by omega,
      Nat.cast_zero, sub_zero, Nat.cast_one, mul_one] at hep
    exact Int.ofNat.inj hep
  · rw [htop, finrank_top] at hq
    rw [hker, finrank_bot, htop, show finrank k ((k →ₗ[k] k) ⧸ (⊤ : Submodule k (k →ₗ[k] k))) = 0
      by omega, Nat.cast_zero, sub_zero, mul_zero] at hep
    exact Int.ofNat.inj hep
/-- Tame crystalline module over `(R', τ)`: inertia action on `R'ˣ` and semilinear `frobAct`. -/
structure CrystallineTameModule (R' M' : Type*) [CommRing R'] [AddCommGroup M'] [Module R' M']
    (τ : R' →+* R') where
  /-- Action of tame inertia units `u : R'ˣ` as `R'`-linear automorphisms of `M'`. -/
  inertiaAct : R'ˣ → (M' →ₗ[R'] M')
  /-- Semilinear crystalline Frobenius operator on `M'`. -/
  frobAct : M' →ₛₗ[τ] M'
@[scoped ext] theorem crystallineTameModule_ext {T₁ T₂ : CrystallineTameModule R M₁ σ}
    (hi : T₁.inertiaAct = T₂.inertiaAct) (hf : T₁.frobAct = T₂.frobAct) : T₁ = T₂ :=
  match T₁, T₂, hi, hf with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Law predicate for a crystalline tame module: group-action axioms and bijective `frobAct`. -/
def IsCrystallineTameModule (T : CrystallineTameModule R M₁ σ) : Prop :=
  T.inertiaAct 1 = LinearMap.id ∧
    (∀ u v : Rˣ, T.inertiaAct (u * v) = (T.inertiaAct u).comp (T.inertiaAct v)) ∧
    Function.Bijective T.frobAct
/-- Tame crystalline realization `T_cris` associated to an adapted complex `C`. -/
def tameCrystRealization (C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂) :
    CrystallineTameModule R M₁ σ where
  inertiaAct u := ∑ i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight,
    ((u ^ i : Rˣ) : R) • ((D₁.toFiltered.fil i).subtype.comp (C.proj i))
  frobAct := summedPhi C
section CrystHelpers
variable [RingHomInvPair σ σ'] {C : ExtensionComplex R₀ R M₁ M₂ σ σ' D₁ D₂}
private theorem proj_inertiaAct_eq (hC : IsAdaptedExtensionComplex C) (u : Rˣ) {k : ℤ}
    (hk : k ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight) (y : M₁) :
    (C.proj k ((tameCrystRealization C).inertiaAct u y) : M₁) =
      ((u ^ k : Rˣ) : R) • (C.proj k y : M₁) := by
  simp only [tameCrystRealization, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]
  rw [map_sum, Submodule.coe_sum, Finset.sum_eq_single k (fun r hr hrk ↦ by
    rw [LinearMap.map_smul, Submodule.coe_smul, proj_orth hC hr (Ne.symm hrk) y, Submodule.coe_zero,
      smul_zero]) (fun hk' ↦ False.elim (hk' hk)), LinearMap.map_smul, Submodule.coe_smul,
    proj_idem hC hk y]
private theorem inertiaAct_proj_eq (hC : IsAdaptedExtensionComplex C) (u : Rˣ) {i : ℤ}
    (hi : i ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight) (z : M₁) :
    (tameCrystRealization C).inertiaAct u (C.proj i z : M₁) =
      ((u ^ i : Rˣ) : R) • (C.proj i z : M₁) := by
  simp only [tameCrystRealization, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]
  rw [Finset.sum_eq_single i (fun r _ hri ↦ by
    rw [proj_orth hC hi hri z, Submodule.coe_zero, smul_zero]) (fun hi' ↦ False.elim (hi' hi)),
    proj_idem hC hi z]
theorem isCrystallineTameModule_realization (hC : IsAdaptedExtensionComplex C)
    (hD₁ : IsDividedFrobenius D₁) : IsCrystallineTameModule (tameCrystRealization C) := by
  have hinv := summedPhi_invSumPhi_inverse hC
  refine ⟨LinearMap.ext fun x ↦ ?_, fun u v ↦ LinearMap.ext fun x ↦ ?_,
    ⟨hinv.1.injective, hinv.2.surjective⟩⟩
  · simp only [tameCrystRealization, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, one_zpow, Units.val_one, one_smul, LinearMap.id_apply]
    simpa [max_self] using hC.1 D₁.toFiltered.minWeight ⟨x, hD₁.1.2.2.1.symm ▸ Submodule.mem_top⟩
  · have hin_eq (w : Rˣ) (y : M₁) : (tameCrystRealization C).inertiaAct w y =
        ∑ k ∈ Finset.Icc D₁.toFiltered.minWeight D₁.toFiltered.maxWeight,
          ((w ^ k : Rˣ) : R) • (C.proj k y : M₁) := by
      simp [tameCrystRealization]
    rw [LinearMap.comp_apply, hin_eq (u * v) x, hin_eq u ((tameCrystRealization C).inertiaAct v x)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [proj_inertiaAct_eq hC v hk x, mul_zpow, Units.val_mul, mul_smul]
end CrystHelpers
private theorem zmod_units_zpow_eq_iff_short {l : ℕ} (hlp : Nat.Prime l) {a b i j : ℤ}
    (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) (hab : b - a ≤ (l : ℤ) - 2) :
    (∀ u : (ZMod l)ˣ, u ^ i = u ^ j) ↔ i = j := by
  let _ : Fact (Nat.Prime l) := ⟨hlp⟩
  refine ⟨fun h ↦ ?_, fun h u ↦ h ▸ rfl⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod l)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hlp] at hg
  let d : ℕ := (i - j).natAbs
  have hpow : g ^ d = 1 := by
    rcases le_total j i with hji | hij
    · rw [← zpow_natCast, Int.natAbs_of_nonneg (sub_nonneg.mpr hji), zpow_sub, h g, mul_inv_cancel]
    · have hd_eq : (d : ℤ) = j - i := by
        change ((i - j).natAbs : ℤ) = j - i
        rw [show i - j = -(j - i) by ring, Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      rw [← zpow_natCast, hd_eq, zpow_sub, (h g).symm, mul_inv_cancel]
  have hd0 := Nat.eq_zero_of_dvd_of_lt (hg ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow) (by omega)
  exact Int.eq_of_sub_eq_zero (Int.natAbs_eq_zero.mp hd0)
theorem full_and_strict_of_tameCryst_short {l : ℕ} (hlp : Nat.Prime l) {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module (ZMod l) N₁] [Module.Finite (ZMod l) N₁] [AddCommGroup N₂]
    [Module (ZMod l) N₂] [Module.Finite (ZMod l) N₂]
    {E₁ : DividedFrobeniusModule (ZMod l) N₁ (RingHom.id (ZMod l))}
    {E₂ : DividedFrobeniusModule (ZMod l) N₂ (RingHom.id (ZMod l))}
    {C₁ : ExtensionComplex (ZMod l) (ZMod l) N₁ N₁ (RingHom.id _) (RingHom.id _) E₁ E₁}
    {C₂ : ExtensionComplex (ZMod l) (ZMod l) N₂ N₂ (RingHom.id _) (RingHom.id _) E₂ E₂}
    (hSD₁ : IsShortStronglyDivisible E₁) (hSD₂ : IsShortStronglyDivisible E₂)
    (hC₁ : IsAdaptedExtensionComplex C₁) (hC₂ : IsAdaptedExtensionComplex C₂)
    (hl₁ : E₁.primeBound = l) (hl₂ : E₂.primeBound = l)
    (hmin : E₁.toFiltered.minWeight = E₂.toFiltered.minWeight)
    (hmax : E₁.toFiltered.maxWeight = E₂.toFiltered.maxWeight) (h : N₁ →ₗ[ZMod l] N₂)
    (hinertia : ∀ u : (ZMod l)ˣ, h.comp ((tameCrystRealization C₁).inertiaAct u) =
      ((tameCrystRealization C₂).inertiaAct u).comp h)
    (hfrob : h.comp (tameCrystRealization C₁).frobAct = (tameCrystRealization C₂).frobAct.comp h) :
    ∃ f : FontaineLaffailleHom E₁ E₂, f.toLinearMap = h ∧ IsStrictFiltrationHom f := by
  let _ : Fact (Nat.Prime l) := ⟨hlp⟩
  let S := Finset.Icc E₁.toFiltered.minWeight E₁.toFiltered.maxWeight
  have hS₂ : Finset.Icc E₂.toFiltered.minWeight E₂.toFiltered.maxWeight = S := hmin ▸ hmax ▸ rfl
  have hab_short : E₁.toFiltered.maxWeight - E₁.toFiltered.minWeight ≤ (l : ℤ) - 2 := by
    simpa [hl₁] using hSD₁.2.2.2
  have horth : ∀ i ∈ S, ∀ k ∈ S, k ≠ i → ∀ x : N₁,
      (C₂.proj k (h (C₁.proj i x : N₁)) : N₂) = 0 := fun i hi k hk hki x ↦ by
    have hneq_u : ¬ ∀ u : (ZMod l)ˣ, u ^ i = u ^ k := fun hu ↦ hki ((zmod_units_zpow_eq_iff_short
      hlp (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hk) hab_short).mp hu).symm
    obtain ⟨u, hu_ne⟩ := not_forall.mp hneq_u
    have hin_x := LinearMap.congr_fun (hinertia u) (C₁.proj i x : N₁)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inertiaAct_proj_eq hC₁ u hi x,
      LinearMap.map_smul] at hin_x
    have hproj_k := congrArg (fun y : N₂ ↦ (C₂.proj k y : N₂)) hin_x
    rw [LinearMap.map_smul, Submodule.coe_smul,
      proj_inertiaAct_eq hC₂ u (hS₂ ▸ hk) (h (C₁.proj i x : N₁))] at hproj_k
    have hsub0 : (((u ^ i : (ZMod l)ˣ) : ZMod l) - ((u ^ k : (ZMod l)ˣ) : ZMod l)) •
        (C₂.proj k (h (C₁.proj i x : N₁)) : N₂) = 0 := by rw [sub_smul, hproj_k, sub_self]
    exact (smul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr (fun hv ↦ hu_ne (Units.ext hv)))
  have hkeep : ∀ i ∈ S, ∀ x : N₁,
      h (C₁.proj i x : N₁) = (C₂.proj i (h (C₁.proj i x : N₁)) : N₂) := fun i hi x ↦ by
    have hsum₂ := hC₂.1 E₂.toFiltered.minWeight
      ⟨h (C₁.proj i x : N₁), hSD₂.1.1.1.2.2.1.symm ▸ Submodule.mem_top⟩
    rw [max_self, hS₂] at hsum₂
    exact hsum₂.symm.trans (Finset.sum_eq_single i (fun k hk hki ↦ horth i hi k hk hki x)
      (fun hi' ↦ False.elim (hi' hi)))
  have hh_fil : h ∈ homFilZero E₁.toFiltered E₂.toFiltered := fun j x hx ↦ by
    have hc1 := hC₁.1 j ⟨x, hx⟩
    change (∑ i ∈ Finset.Icc (max E₁.toFiltered.minWeight j) E₁.toFiltered.maxWeight,
      (C₁.proj i x : N₁)) = x at hc1
    rw [← hc1, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hiS : i ∈ S := Finset.mem_Icc.mpr
      ⟨le_trans (le_max_left _ _) (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
    rw [hkeep i hiS x]
    exact fil_antitone hSD₂.1.1.1 (le_trans (le_max_right _ _) (Finset.mem_Icc.mp hi).1)
      (C₂.proj i (h (C₁.proj i x : N₁))).2
  let f := mkHomOfFilZero ⟨h, hh_fil⟩
  have hf_hom : IsFontaineLaffailleHom f := ⟨fun _ _ ↦ rfl,
    linear_comp_phi_of_proj hSD₁.1.1 hSD₂.1.1 (hl₁.trans hl₂.symm) C₁.proj hC₁.1 ⟨h, hh_fil⟩ h
      fun i hi z ↦ by
        have hfr_z := LinearMap.congr_fun hfrob (C₁.proj i z : N₁)
        change h (summedPhi C₁ (C₁.proj i z : N₁)) = summedPhi C₂ (h (C₁.proj i z : N₁)) at hfr_z
        rw [summedPhi_proj_eq hC₁ hi z, hkeep i hi z, summedPhi_proj_eq hC₂ (hS₂ ▸ hi)] at hfr_z
        exact hfr_z.trans (congrArg (E₂.phi i) (Subtype.ext (hkeep i hi z).symm))⟩
  exact ⟨f, rfl, isStrictFiltrationHom_of_stronglyDivisible (τ' := RingHom.id (ZMod l))
    hSD₁.1 hSD₂.1 (by rw [hl₁, ZMod.natCast_self]) (by rw [hl₂, ZMod.natCast_self]) hf_hom⟩
end ExtensionAndRealization
/-! ### 5. Multi-Rank Realizations and Genuine Sharpness Counterexamples -/
section RealizationsAndCounterexamples
/-- Rank-one filtered module over `ZMod 5` concentrated in Hodge-Tate weight `0`. -/
def tateFilteredModFiveZero : FilteredModule (ZMod 5) (ZMod 5) :=
  { fil := fun i ↦ if i ≤ 0 then ⊤ else ⊥, minWeight := 0, maxWeight := 0 }
/-- Rank-one filtered module over `ZMod 7` concentrated in Hodge-Tate weight `2` on `[0, 2]`. -/
def tateFilteredModSevenTwo : FilteredModule (ZMod 7) (ZMod 7) :=
  { fil := fun i ↦ if i ≤ 2 then ⊤ else ⊥, minWeight := 0, maxWeight := 2 }
private theorem isAdmissible_stepFil (R : Type) [CommRing R] {a w : ℤ} (haw : a ≤ w) :
    IsAdmissibleFiltered
      { fil := fun i ↦ if i ≤ w then (⊤ : Submodule R R) else ⊥
        minWeight := a
        maxWeight := w } := by
  refine ⟨haw, fun i ↦ ?_, by simp [haw], by simp⟩
  by_cases h1 : i + 1 ≤ w
  · simp [h1, show i ≤ w by omega]
  · simp [h1]
private theorem prime_five : Nat.Prime 5 :=
  Nat.prime_def_lt.mpr ⟨by omega, fun m hm5 ⟨k, hk⟩ ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · omega
    · rfl
    · omega
    · omega
    · omega⟩
private theorem zmod5_zero_ne_one : (0 : ZMod 5) ≠ 1 := fun h ↦
  Nat.zero_ne_one (congrArg ZMod.val h)
private theorem zmod5_two_mul_three : (2 : ZMod 5) * 3 = 1 := by
  change ((6 : ℕ) : ZMod 5) = 1
  rw [show (6 : ℕ) = 5 + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
theorem isShortFiltered_ground_tate : IsAdmissibleFiltered tateFilteredModFiveZero ∧
    IsShortFiltered 5 tateFilteredModFiveZero ∧ IsShortFiltered 7 tateFilteredModSevenTwo :=
  ⟨isAdmissible_stepFil (ZMod 5) le_rfl,
    ⟨isAdmissible_stepFil (ZMod 5) le_rfl, by omega, by simp [tateFilteredModFiveZero]⟩,
    ⟨isAdmissible_stepFil (ZMod 7) (by omega : (0 : ℤ) ≤ 2), by omega,
      by simp [tateFilteredModSevenTwo]⟩⟩
/-- Closed rank-one Tate module `k(0)` over `ZMod 5` at weight `0` with Frobenius eigenvalue `1`. -/
def tateModFiveZero : DividedFrobeniusModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) :=
  { toFiltered := tateFilteredModFiveZero, phi := fun i ↦ if i = 0 then Submodule.subtype _ else 0,
    primeBound := 5 }
/-- Closed rank-one Tate module `k(1)_2` over `ZMod 5` at weight `-1` with Frobenius factor `2`. -/
def tateModFiveOneDistinct : DividedFrobeniusModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) where
  toFiltered := shiftFiltered tateFilteredModFiveZero 1
  phi i := if i = -1 then (LinearMap.mulLeft (ZMod 5) 2).comp (Submodule.subtype _) else 0
  primeBound := 5
/-- Closed rank-one module over `ZMod 5` at boundary weight `4 = l - 1` on `[0, 4]`. -/
def tateModFiveFour : DividedFrobeniusModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) where
  toFiltered := { fil := fun i ↦ if i ≤ 4 then ⊤ else ⊥, minWeight := 0, maxWeight := 4 }
  phi i := if i = 4 then Submodule.subtype _ else 0
  primeBound := 5
/-- Rank-two upper-unitriangular crystalline extension over `ZMod 5` in weights `{0, 1}`. -/
def rankTwoExtModFive : DividedFrobeniusModule (ZMod 5) (Fin 2 → ZMod 5) (RingHom.id (ZMod 5)) :=
  adaptedDividedFrobenius (ZMod 5) 5 0 1 ![0, 1] (Matrix.of fun i j ↦ if i ≤ j then 1 else 0)
/-- Rank-two upper-unitriangular crystalline extension over `ZMod 7` in weights `{0, 2}`. -/
def rankTwoExtModSeven : DividedFrobeniusModule (ZMod 7) (Fin 2 → ZMod 7) (RingHom.id (ZMod 7)) :=
  adaptedDividedFrobenius (ZMod 7) 7 0 2 ![0, 2] (Matrix.of fun i j ↦ if i ≤ j then 1 else 0)
/-- Rank-three filtered Fontaine-Laffaille module over `ZMod 5` in weights `{0, 1, 2}`. -/
def rankThreeModFive : DividedFrobeniusModule (ZMod 5) (Fin 3 → ZMod 5) (RingHom.id (ZMod 5)) :=
  adaptedDividedFrobenius (ZMod 5) 5 0 2 ![0, 1, 2] (Matrix.of fun i j ↦ if i ≤ j then 1 else 0)
/-- Rank-three filtered Fontaine-Laffaille module over `ZMod 7` in weights `{0, 1, 2}`. -/
def rankThreeModSeven : DividedFrobeniusModule (ZMod 7) (Fin 3 → ZMod 7) (RingHom.id (ZMod 7)) :=
  adaptedDividedFrobenius (ZMod 7) 7 0 2 ![0, 1, 2] (Matrix.of fun i j ↦ if i ≤ j then 1 else 0)
private theorem isShortSD_upperTri2 (R : Type) [CommRing R] {l : ℕ} {b : ℤ} (hl : 3 ≤ l)
    (hb : 0 ≤ b) (hshort : b - 0 ≤ (l : ℤ) - 2) :
    IsShortStronglyDivisible (adaptedDividedFrobenius R l 0 b ![0, b]
      (Matrix.of fun i j : Fin 2 ↦ if i ≤ j then (1 : R) else 0)) := by
  have hw : ∀ j : Fin 2, (0 : ℤ) ≤ (![0, b] : Fin 2 → ℤ) j ∧ (![0, b] : Fin 2 → ℤ) j ≤ b :=
    Fin.cases ⟨le_rfl, hb⟩ (Fin.cases ⟨hb, le_rfl⟩ fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2))
  refine ⟨(isStronglyDivisible_adapted_iff_isUnit_det _ (by omega) hb hw).mpr ?_,
    ⟨isAdmissibleFiltered_adapted hb hw, hl, hshort⟩⟩
  rw [Matrix.det_fin_two]
  simp
private theorem hw3_bounds : ∀ j : Fin 3, (0 : ℤ) ≤ (![0, 1, 2] : Fin 3 → ℤ) j ∧
    (![0, 1, 2] : Fin 3 → ℤ) j ≤ 2 :=
  Fin.cases (by simp) (Fin.cases (by simp)
    (Fin.cases (by simp) fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)))
theorem isShortStronglyDivisible_multiRank :
    IsStronglyDivisible (adaptedDividedFrobenius (ZMod 25) 5 0 1 ![0, 1]
      (Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0)) ∧
    IsShortStronglyDivisible (adaptedDividedFrobenius (ZMod 49) 7 0 2 ![0, 2]
      (Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0)) ∧
    IsShortStronglyDivisible (adaptedDividedFrobenius ℚ 5 0 1 ![0, 1]
      (Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0)) ∧
    IsShortStronglyDivisible rankThreeModFive := by
  refine ⟨(isShortSD_upperTri2 (ZMod 25) (by omega) (by omega) (by omega)).1,
    isShortSD_upperTri2 (ZMod 49) (by omega) (by omega) (by omega),
    isShortSD_upperTri2 ℚ (by omega) (by omega) (by omega),
    ⟨?_, ⟨isAdmissibleFiltered_adapted (by omega) hw3_bounds,
      by simp [rankThreeModFive, adaptedDividedFrobenius],
      by simp [rankThreeModFive, adaptedDividedFrobenius, adaptedFiltered]⟩⟩⟩
  rw [rankThreeModFive,
    isStronglyDivisible_adapted_iff_isUnit_det _ (by omega) (by omega) hw3_bounds,
    Matrix.det_fin_three]
  simp
theorem isShortStronglyDivisible_modFive_modSeven : IsShortStronglyDivisible rankTwoExtModFive ∧
    IsShortStronglyDivisible rankTwoExtModSeven ∧ IsShortStronglyDivisible rankThreeModSeven := by
  refine ⟨isShortSD_upperTri2 (ZMod 5) (by omega) (by omega) (by omega),
    isShortSD_upperTri2 (ZMod 7) (by omega) (by omega) (by omega),
    ⟨?_, ⟨isAdmissibleFiltered_adapted (by omega) hw3_bounds,
      by simp [rankThreeModSeven, adaptedDividedFrobenius],
      by simp [rankThreeModSeven, adaptedDividedFrobenius, adaptedFiltered]⟩⟩⟩
  rw [rankThreeModSeven,
    isStronglyDivisible_adapted_iff_isUnit_det _ (by omega) (by omega) hw3_bounds,
    Matrix.det_fin_three]
  simp
private theorem isSD_singleModFive (D : DividedFrobeniusModule (ZMod 5) (ZMod 5)
    (RingHom.id (ZMod 5))) (hF : IsAdmissibleFiltered D.toFiltered) (hl : D.primeBound = 5)
    (w : ℤ) (hw_mem : w ∈ Finset.Icc D.toFiltered.minWeight D.toFiltered.maxWeight)
    (hw_bot : D.toFiltered.fil (w + 1) = ⊥) (hphi_ne : ∀ i : ℤ, i ≠ w → D.phi i = 0)
    (hsurj_w : ∀ y : ZMod 5, ∃ x : D.toFiltered.fil w, D.phi w x = y) : IsStronglyDivisible D := by
  have hDF : IsDividedFrobenius D := ⟨hF, by omega, fun i x h1 h2 ↦ by
    rw [hl, ZMod.natCast_self, zero_smul]
    by_cases hi : i = w
    · subst hi
      have hx0 : x = 0 := (Submodule.mem_bot (R := ZMod 5)).mp (by rwa [← hw_bot])
      rw [show (⟨x, h1⟩ : D.toFiltered.fil i) = 0 from Subtype.ext hx0, map_zero]
    · rw [hphi_ne i hi, LinearMap.zero_apply]⟩
  exact ⟨hDF, eq_top_iff.mpr fun y _ ↦ Finset.le_sup (f := fun i ↦ LinearMap.range (D.phi i))
    hw_mem (hsurj_w y)⟩
/-- Non-strongly-divisible filtered Frobenius module over `ZMod 5` with zero divided Frobenius. -/
def nonDivisibleModFive : DividedFrobeniusModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) :=
  { toFiltered := tateFilteredModFiveZero, phi := fun _ ↦ 0, primeBound := 5 }
/-- Closed ground identity morphism on `tateModFiveZero`. -/
def idHomModFive : FontaineLaffailleHom tateModFiveZero tateModFiveZero :=
  idFontaineLaffailleHom tateModFiveZero
/-- Ground Fontaine-Laffaille morphism `nonDivisibleModFive → tateModFiveFour` via `id`. -/
def nonStrictHomModFive : FontaineLaffailleHom nonDivisibleModFive tateModFiveFour where
  toLinearMap := LinearMap.id
  filMap i := ((LinearMap.id).domRestrict (nonDivisibleModFive.toFiltered.fil i)).codRestrict
    (tateModFiveFour.toFiltered.fil i) fun x ↦ by
      have hx : x.1 ∈ (if i ≤ 0 then (⊤ : Submodule (ZMod 5) (ZMod 5)) else ⊥) := x.2
      change x.1 ∈ (if i ≤ 4 then (⊤ : Submodule (ZMod 5) (ZMod 5)) else ⊥)
      by_cases h0 : i ≤ 0
      · simp [show i ≤ 4 by omega]
      · simp only [h0, ↓reduceIte, Submodule.mem_bot] at hx
        exact hx ▸ Submodule.zero_mem _
theorem isFontaineLaffailleHom_nonStrictHomModFive : IsFontaineLaffailleHom idHomModFive ∧
    IsDividedFrobenius nonDivisibleModFive ∧ IsStronglyDivisible tateModFiveFour ∧
    IsFontaineLaffailleHom nonStrictHomModFive := by
  have hSD4 := isSD_singleModFive tateModFiveFour
    (isAdmissible_stepFil (ZMod 5) (by omega : (0 : ℤ) ≤ 4)) rfl 4
    (by simp [tateModFiveFour])
    (by simp [tateModFiveFour]) (fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hi h))
    (fun y ↦ ⟨⟨y, by simp [tateModFiveFour]⟩, rfl⟩)
  have hf_hom : IsFontaineLaffailleHom nonStrictHomModFive := ⟨fun _ _ ↦ rfl, fun i x ↦ by
    change (0 : ZMod 5) = tateModFiveFour.phi i (nonStrictHomModFive.filMap i x)
    by_cases hi4 : i = 4
    · subst hi4
      exact (by simpa [nonDivisibleModFive, tateFilteredModFiveZero] using x.2 : x.1 = 0).symm
    · rw [show tateModFiveFour.phi i = 0 from ite_eq_right_iff.mpr fun h ↦ False.elim (hi4 h),
        LinearMap.zero_apply]⟩
  exact ⟨isFontaineLaffailleHom_id tateModFiveZero,
    ⟨isShortFiltered_ground_tate.1, by simp [nonDivisibleModFive],
      fun _ _ _ _ ↦ (zero_smul _ _).symm⟩, hSD4, hf_hom⟩
theorem sharpness_without_strongDivisibility :
    ¬ IsStronglyDivisible nonDivisibleModFive ∧ ¬ IsStrictFiltrationHom nonStrictHomModFive := by
  refine ⟨fun hSD ↦ ?_, fun hst ↦ ?_⟩
  · have h1 : (1 : ZMod 5) ∈ phiImageSup nonDivisibleModFive := hSD.2.symm ▸ Submodule.mem_top
    have hbot : phiImageSup nonDivisibleModFive = ⊥ :=
      le_antisymm (Finset.sup_le fun _ _ _ ⟨_, hx⟩ ↦ hx ▸ Submodule.zero_mem ⊥) bot_le
    rw [hbot, Submodule.mem_bot] at h1
    exact zmod5_zero_ne_one h1.symm
  · have hmem : (1 : ZMod 5) ∈
        tateModFiveFour.toFiltered.fil 4 ⊓ LinearMap.range nonStrictHomModFive.toLinearMap :=
      ⟨by simp [tateModFiveFour], ⟨1, rfl⟩⟩
    rw [← hst.2 4] at hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    have hx0 : x = 0 := by simpa [nonDivisibleModFive, tateFilteredModFiveZero] using hx
    exact zmod5_zero_ne_one (hx0 ▸ hfx : (0 : ZMod 5) = 1)
/-- Closed ground tame crystalline module for `k(0)` over `ZMod 5`. -/
def crystTameModFiveZero : CrystallineTameModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) :=
  { inertiaAct := fun _ ↦ LinearMap.id, frobAct := LinearMap.id }
/-- Closed ground tame crystalline module for `k(4)` over `ZMod 5` at weight `4 = l - 1`. -/
def crystTameModFiveFour : CrystallineTameModule (ZMod 5) (ZMod 5) (RingHom.id (ZMod 5)) where
  inertiaAct u := LinearMap.mulLeft (ZMod 5) ((u ^ (4 : ℤ) : (ZMod 5)ˣ) : ZMod 5)
  frobAct := LinearMap.id
theorem isGroundTateAndCryst_valid : IsShortStronglyDivisible tateModFiveZero ∧
    IsShortStronglyDivisible tateModFiveOneDistinct ∧
    IsCrystallineTameModule crystTameModFiveZero ∧
    IsCrystallineTameModule crystTameModFiveFour := by
  have hSD0 : IsShortStronglyDivisible tateModFiveZero := ⟨isSD_singleModFive tateModFiveZero
    isShortFiltered_ground_tate.1 rfl 0
    (by simp [tateModFiveZero, tateFilteredModFiveZero])
    (by simp [tateModFiveZero, tateFilteredModFiveZero])
    (fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hi h))
    (fun y ↦ ⟨⟨y, by simp [tateModFiveZero, tateFilteredModFiveZero]⟩, rfl⟩),
    isShortFiltered_ground_tate.2.1⟩
  have hSF1 := isShortFiltered_shiftFiltered isShortFiltered_ground_tate.2.1 1
  have hSD1 : IsShortStronglyDivisible tateModFiveOneDistinct := ⟨isSD_singleModFive
    tateModFiveOneDistinct hSF1.1 rfl (-1)
    (by simp [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero])
    (by simp [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero])
    (fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hi h))
    (fun y ↦ ⟨⟨3 * y, by simp [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero]⟩, by
      change 2 * (3 * y) = y
      rw [← mul_assoc, zmod5_two_mul_three, one_mul]⟩), hSF1⟩
  exact ⟨hSD0, hSD1, ⟨rfl, fun _ _ ↦ rfl, Function.bijective_id⟩,
    ⟨LinearMap.ext fun x ↦ by simp [crystTameModFiveFour],
      fun u v ↦ LinearMap.ext fun x ↦ by
        simp only [crystTameModFiveFour, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_zpow,
          Units.val_mul]
        ring, Function.bijective_id⟩⟩
theorem sharpness_boundary_spread_l_sub_one : crystTameModFiveZero = crystTameModFiveFour ∧
    LinearMap.id ∈ homFilZero tateModFiveZero.toFiltered tateModFiveFour.toFiltered ∧
    (tateModFiveZero.toFiltered.fil 4).map LinearMap.id ≠
      tateModFiveFour.toFiltered.fil 4 ⊓ LinearMap.range LinearMap.id := by
  let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
  refine ⟨crystallineTameModule_ext (funext fun u ↦ LinearMap.ext fun x ↦ ?_) rfl,
    fun i x hx ↦ (nonStrictHomModFive.filMap i ⟨x, hx⟩).2, fun heq ↦ ?_⟩
  · have hu4 : u ^ (4 : ℤ) = 1 := zpow_natCast u 4 ▸ ZMod.units_pow_card_sub_one_eq_one 5 u
    change x = ((u ^ (4 : ℤ) : (ZMod 5)ˣ) : ZMod 5) * x
    rw [hu4, Units.val_one, one_mul]
  · have hmem : (1 : ZMod 5) ∈ tateModFiveFour.toFiltered.fil 4 ⊓ LinearMap.range LinearMap.id :=
      ⟨by simp [tateModFiveFour], ⟨1, rfl⟩⟩
    rw [← heq] at hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    have hx0 : x = 0 := by simpa [tateModFiveZero, tateFilteredModFiveZero] using hx
    exact zmod5_zero_ne_one (hx0 ▸ hfx : (0 : ZMod 5) = 1)
/-- Closed ground `ExtensionComplex` for `Ext¹_FL(k(0)_1, k(1)_2)` (`r = 0 < s = 1`). -/
def extComplexModFiveLT : ExtensionComplex (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
    (RingHom.id (ZMod 5)) (RingHom.id (ZMod 5)) tateModFiveZero tateModFiveOneDistinct where
  proj i := if hi : i = 0 then LinearMap.id.codRestrict _ fun _ ↦ by
      simp [tateModFiveZero, tateFilteredModFiveZero, hi] else 0
  invSumPhi := LinearMap.id
  herrMap := 0
/-- Closed ground `ExtensionComplex` for `Ext¹_FL(k(1)_2, k(0)_1)` (`r = 1 > s = 0`). -/
def extComplexModFiveGT : ExtensionComplex (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
    (RingHom.id (ZMod 5)) (RingHom.id (ZMod 5)) tateModFiveOneDistinct tateModFiveZero where
  proj i := if hi : i = -1 then LinearMap.id.codRestrict _ fun _ ↦ by
      simp [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero, hi] else 0
  invSumPhi := LinearMap.mulLeft (ZMod 5) 3
  herrMap := (homFilZero tateModFiveOneDistinct.toFiltered tateModFiveZero.toFiltered).subtype
private theorem homFilZero_lt_eq_bot :
    homFilZero tateModFiveZero.toFiltered tateModFiveOneDistinct.toFiltered = ⊥ := by
  refine eq_bot_iff.mpr fun u hu ↦ LinearMap.ext fun x ↦ ?_
  have h0 : u 1 = 0 := by
    simpa [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero] using
      hu 0 1 (by simp [tateModFiveZero, tateFilteredModFiveZero])
  have hx : u x = x • u 1 := by simpa [mul_one] using u.map_smul x (1 : ZMod 5)
  rw [hx, h0, smul_zero, LinearMap.zero_apply]
private theorem isAdapted_singleWeight {D₁ D₂ : DividedFrobeniusModule (ZMod 5) (ZMod 5)
    (RingHom.id (ZMod 5))} {C : ExtensionComplex (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
    (RingHom.id _) (RingHom.id _) D₁ D₂} (w : ℤ) (hmin : D₁.toFiltered.minWeight = w)
    (hmax : D₁.toFiltered.maxWeight = w) (hbot : ∀ j : ℤ, w < j → D₁.toFiltered.fil j = ⊥)
    (hproj_w : ∀ x : ZMod 5, (C.proj w x : ZMod 5) = x) (hproj_ne : ∀ k : ℤ, k ≠ w → C.proj k = 0)
    (hinv : ∀ x y : ZMod 5, summedPhi C x = y ↔ x = C.invSumPhi y) (hphi2 : D₂.phi w = 0)
    (hherr : ∀ u : homFilZero D₁.toFiltered D₂.toFiltered, C.herrMap u = u.1) :
    IsAdaptedExtensionComplex C := by
  refine ⟨fun j x ↦ ?_, fun i k hi x ↦ ?_, hinv, fun u ↦ ?_⟩
  · by_cases hj : j ≤ w
    · simpa [hmin, hmax, max_eq_left hj] using hproj_w x.1
    · rw [hmin, hmax, Finset.Icc_eq_empty (not_le.mpr (lt_of_lt_of_le (not_le.mp hj)
        (le_max_right w j))), Finset.sum_empty]
      exact ((Submodule.mem_bot (R := ZMod 5)).mp (hbot j (not_le.mp hj) ▸ x.2)).symm
  · rcases Finset.mem_singleton.mp (by rwa [hmin, hmax, Finset.Icc_self] at hi) with rfl
    by_cases hk : k = i
    · subst hk
      simp [hproj_w]
    · simp [hk, hproj_ne k hk]
  · rw [hherr u, frobTwistedHom, hmin, hmax, Finset.Icc_self, Finset.sum_singleton, hphi2,
      LinearMap.zero_comp, LinearMap.zero_comp, sub_zero]
theorem isAdaptedExtensionComplex_ground : IsAdaptedExtensionComplex extComplexModFiveLT ∧
    IsAdaptedExtensionComplex extComplexModFiveGT := by
  refine ⟨isAdapted_singleWeight 0 rfl rfl
    (fun j hj ↦ by simp [tateModFiveZero, tateFilteredModFiveZero, not_le.mpr hj])
    (fun _ ↦ rfl) (fun k hk ↦ by simp [extComplexModFiveLT, hk]) (fun x y ↦ ?_) rfl (fun u ↦ ?_),
    isAdapted_singleWeight (-1) rfl rfl (fun j hj ↦ by
      simp [tateModFiveOneDistinct, shiftFiltered, tateFilteredModFiveZero,
        show ¬ j + 1 ≤ 0 by omega])
    (fun _ ↦ rfl) (fun k hk ↦ by simp [extComplexModFiveGT, hk]) (fun x y ↦ ?_) rfl (fun _ ↦ rfl)⟩
  · simp only [summedPhi, extComplexModFiveLT, tateModFiveZero, tateFilteredModFiveZero,
      Finset.Icc_self, Finset.sum_singleton, ↓reduceDIte, ↓reduceIte, LinearMap.comp_apply,
      LinearMap.id_apply, Submodule.coe_subtype]
    exact Iff.rfl
  · exact ((Submodule.mem_bot (R := ZMod 5)).mp
      ((SetLike.ext_iff.mp homFilZero_lt_eq_bot u.1).mp u.2)).symm
  · have hlhs : summedPhi extComplexModFiveGT x = 2 * x := by
      simp only [summedPhi, extComplexModFiveGT, tateModFiveOneDistinct, shiftFiltered,
        tateFilteredModFiveZero, Int.reduceSub, Finset.Icc_self, Finset.sum_singleton, ↓reduceDIte,
        ↓reduceIte, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.coe_subtype]
      rfl
    have h32 : (3 : ZMod 5) * 2 = 1 := mul_comm (3 : ZMod 5) 2 ▸ zmod5_two_mul_three
    rw [hlhs]
    change 2 * x = y ↔ x = 3 * y
    exact ⟨fun h ↦ by rw [← h, ← mul_assoc, h32, one_mul],
      fun h ↦ by rw [h, ← mul_assoc, zmod5_two_mul_three, one_mul]⟩
theorem sharpness_extOneFL_asymmetry : finrank (ZMod 5) (extOneFL extComplexModFiveLT) = 1 ∧
    finrank (ZMod 5) (extOneFL extComplexModFiveGT) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hfil_top : homFilZero tateModFiveOneDistinct.toFiltered tateModFiveZero.toFiltered = ⊤ :=
    eq_top_iff.mpr fun u _ i x hx ↦ by
      change x ∈ (if i + 1 ≤ 0 then (⊤ : Submodule (ZMod 5) (ZMod 5)) else ⊥) at hx
      change u x ∈ (if i ≤ 0 then (⊤ : Submodule (ZMod 5) (ZMod 5)) else ⊥)
      by_cases hi : i + 1 ≤ 0
      · simp [show i ≤ 0 by omega]
      · simp only [hi, ↓reduceIte, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _
  have hker_gt : homFL extComplexModFiveGT = ⊥ := eq_bot_iff.mpr fun _ hu ↦ Subtype.ext hu
  exact ⟨((finrank_extOneFL_tate_asymmetry extComplexModFiveLT).1 homFilZero_lt_eq_bot).trans
    (finrank_self _), (finrank_extOneFL_tate_asymmetry extComplexModFiveGT).2 hfil_top hker_gt⟩
end RealizationsAndCounterexamples

end NumberTheory.GaloisDeformation.FontaineLaffLift
