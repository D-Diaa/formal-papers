module

public import PaperLib.RingTheory.LaurentSeries.Virasoro

/-!
# The Virasoro Lie Algebra and Its Center

Over a characteristic-zero field `K`, this module constructs the Virasoro Lie algebra
`VirasoroAlgebra K` with explicit basis `{c} ∪ {l_i : i ∈ ℤ}` and commutation relation
`⁅l_i, l_j⁆ = (j - i) • l_{i+j} + δ_{i,-j} ((i^3 - i) / 12) • c` (`c` central). Rather than
verifying the Jacobi identity by multi-branch index casework, we embed `VirasoroAlgebra K`
injectively into the formal Laurent Gelfand–Fuks central extension `VirasoroLieAlgebra K` and
pull back the Lie ring axioms, then prove that the center of `VirasoroAlgebra K` is spanned by `c`.

## Main declarations

* `VirasoroAlgebra`, `VirasoroAlgebra.basis`, `VirasoroAlgebra.central`, `VirasoroAlgebra.gen`:
  the Virasoro Lie algebra carrier over `[Field K] [CharZero K]` with its standard `Option ℤ`
  basis `{c} ∪ {l_i : i ∈ ℤ}`.
* `VirasoroAlgebra.instLieRing`, `VirasoroAlgebra.instLieAlgebra`, `VirasoroAlgebra.lie_gen_gen`,
  `VirasoroAlgebra.lie_central_left`, `VirasoroAlgebra.lie_central_right`: Lie algebra structure
  and defining mode brackets.
* `VirasoroAlgebra.toVirasoroLieAlgebra`, `VirasoroAlgebra.toVirasoroLieAlgebra_injective`:
  injective Lie algebra embedding into `VirasoroLieAlgebra K`.
* `VirasoroAlgebra.center_toSubmodule_eq_span_central`: one-dimensionality of the center `K c`.
-/

public section

open HahnSeries LieAlgebra
open scoped LaurentSeries

/-- The Virasoro Lie algebra over a field `K` of characteristic zero, modeled on finitely supported
`K`-linear combinations of basis indices `Option ℤ` (`none` for the central generator `c` and
`some i` for the mode generator `l_i`). -/
structure VirasoroAlgebra (K : Type*) [Field K] [CharZero K] where
  /-- Coordinate representation in the standard `{c} ∪ {l_i : i ∈ ℤ}` basis. -/
  toFinsupp : Option ℤ →₀ K

namespace VirasoroAlgebra

section Linear

variable {K : Type*} [Field K] [CharZero K]

@[ext]
theorem ext {x y : VirasoroAlgebra K} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

/-- Zero element of `VirasoroAlgebra K`. -/
instance instZero : Zero (VirasoroAlgebra K) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `VirasoroAlgebra K`. -/
instance instInhabited : Inhabited (VirasoroAlgebra K) := ⟨0⟩

@[simp] theorem toFinsupp_zero : (0 : VirasoroAlgebra K).toFinsupp = 0 := by rfl

/-- Additive commutative group structure on `VirasoroAlgebra K` transported from `Option ℤ →₀ K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (VirasoroAlgebra K) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

@[simp] theorem toFinsupp_add (x y : VirasoroAlgebra K) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl

@[simp] theorem toFinsupp_neg (x : VirasoroAlgebra K) : (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (x y : VirasoroAlgebra K) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

/-- Vector space structure over `K` on `VirasoroAlgebra K`. -/
noncomputable instance instModule : Module K (VirasoroAlgebra K) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem toFinsupp_smul (r : K) (x : VirasoroAlgebra K) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl

variable (K) in
/-- Coordinate `K`-linear isomorphism `(Option ℤ →₀ K) ≃ₗ[K] VirasoroAlgebra K`. -/
noncomputable def ofFinsuppLinearEquiv : (Option ℤ →₀ K) ≃ₗ[K] VirasoroAlgebra K where
  toFun f := ⟨f⟩
  invFun x := x.toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem ofFinsuppLinearEquiv_apply (f : Option ℤ →₀ K) :
    ofFinsuppLinearEquiv K f = ⟨f⟩ := by rfl

@[simp] theorem ofFinsuppLinearEquiv_symm_apply (x : VirasoroAlgebra K) :
    (ofFinsuppLinearEquiv K).symm x = x.toFinsupp := by rfl

variable (K) in
/-- Standard basis of `VirasoroAlgebra K` indexed by `Option ℤ`. -/
noncomputable def basis : Module.Basis (Option ℤ) K (VirasoroAlgebra K) :=
  Module.Basis.ofRepr (ofFinsuppLinearEquiv K).symm

theorem basis_def :
    basis K = Module.Basis.ofRepr (ofFinsuppLinearEquiv K).symm := by rfl

@[simp] theorem basis_repr_apply (x : VirasoroAlgebra K) (idx : Option ℤ) :
    (basis K).repr x idx = x.toFinsupp idx := by rfl

@[simp] theorem toFinsupp_basis (idx : Option ℤ) :
    (basis K idx).toFinsupp = Finsupp.single idx 1 := by
  ext j
  change (basis K).repr (basis K idx) j = _
  rw [Module.Basis.repr_self]

variable (K) in
/-- The distinguished central element `c` of `VirasoroAlgebra K`. -/
noncomputable def central : VirasoroAlgebra K := ⟨Finsupp.single none 1⟩

theorem central_def : central K = ⟨Finsupp.single none 1⟩ := by rfl

variable (K) in
/-- The `i`-th Virasoro mode generator `l_i` (`i ∈ ℤ`) of `VirasoroAlgebra K`. -/
noncomputable def gen (i : ℤ) : VirasoroAlgebra K := ⟨Finsupp.single (some i) 1⟩

theorem gen_def (i : ℤ) : gen K i = ⟨Finsupp.single (some i) 1⟩ := by rfl

@[simp] theorem basis_none : basis K none = central K := by ext; simp [central_def]

@[simp] theorem basis_some (i : ℤ) : basis K (some i) = gen K i := by ext; simp [gen_def]

@[simp] theorem toFinsupp_central : (central K).toFinsupp = Finsupp.single none 1 := by rfl

@[simp] theorem toFinsupp_gen (i : ℤ) : (gen K i).toFinsupp = Finsupp.single (some i) 1 := by rfl

/-- `central K` is nonzero. -/
theorem central_ne_zero : central K ≠ 0 := by
  rw [← basis_none]; exact (basis K).ne_zero none

/-- Every mode generator `gen K i` is nonzero. -/
theorem gen_ne_zero (i : ℤ) : gen K i ≠ 0 := by
  rw [← basis_some]; exact (basis K).ne_zero (some i)

/-- The Virasoro mode map `i ↦ gen K i` is injective. -/
theorem gen_injective : Function.Injective (gen K) := fun i j h ↦ by
  rw [← basis_some, ← basis_some] at h
  exact Option.some.inj ((basis K).injective h)

/-- Nontriviality of `VirasoroAlgebra K`. -/
instance instNontrivial : Nontrivial (VirasoroAlgebra K) :=
  ⟨⟨central K, 0, central_ne_zero⟩⟩

variable (K) in
/-- `VirasoroAlgebra K` is spanned over `K` by the countable basis `Set.range (basis K)`. -/
theorem countable_span_top :
    ∃ s : Set (VirasoroAlgebra K), s.Countable ∧ Submodule.span K s = ⊤ :=
  ⟨Set.range (basis K), Set.countable_range (basis K), (basis K).span_eq⟩

end Linear

section LieBracket

variable (K : Type*) [Field K] [CharZero K]

/-- Basis-pair Virasoro commutator formula on `Option ℤ`. -/
noncomputable def basisPair : Option ℤ → Option ℤ → VirasoroAlgebra K
  | none, _ => 0
  | _, none => 0
  | some i, some j =>
      ((j - i : ℤ) : K) • gen K (i + j) +
        if i + j = 0 then (((i : K) ^ 3 - (i : K)) / 12) • central K else 0

theorem basisPair_def (idx₁ idx₂ : Option ℤ) :
    basisPair K idx₁ idx₂ =
      match idx₁, idx₂ with
      | none, _ => 0
      | _, none => 0
      | some i, some j =>
          ((j - i : ℤ) : K) • gen K (i + j) +
            if i + j = 0 then (((i : K) ^ 3 - (i : K)) / 12) • central K else 0 := by rfl

/-- Bilinear commutator map on `VirasoroAlgebra K` defined via `Finsupp.linearCombination`. -/
noncomputable def virasoroBracket :
    VirasoroAlgebra K →ₗ[K] VirasoroAlgebra K →ₗ[K] VirasoroAlgebra K :=
  (Finsupp.linearCombination K fun idx₁ ↦
    (Finsupp.linearCombination K (basisPair K idx₁)).comp
      (ofFinsuppLinearEquiv K).symm.toLinearMap).comp
    (ofFinsuppLinearEquiv K).symm.toLinearMap

theorem virasoroBracket_def :
    virasoroBracket K =
      (Finsupp.linearCombination K fun idx₁ ↦
        (Finsupp.linearCombination K (basisPair K idx₁)).comp
          (ofFinsuppLinearEquiv K).symm.toLinearMap).comp
        (ofFinsuppLinearEquiv K).symm.toLinearMap := by rfl

@[simp] theorem virasoroBracket_basis (idx₁ idx₂ : Option ℤ) :
    virasoroBracket K (basis K idx₁) (basis K idx₂) = basisPair K idx₁ idx₂ := by
  simp [virasoroBracket]

/-- Underlying `K`-linear embedding of `VirasoroAlgebra K` into `VirasoroLieAlgebra K`, sending
`central K ↦ -2 • centralElement` and `gen K i ↦ (-FormalWitt.gen K i, 0)`. -/
noncomputable def toVirasoroLieAlgebraLinear :
    VirasoroAlgebra K →ₗ[K] VirasoroLieAlgebra K :=
  (Finsupp.linearCombination K fun idx ↦
    match idx with
    | none => (-2 : K) • ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K)
    | some i => ofProd (FormalWitt.gelfandFuksTwoCocycle K) (-FormalWitt.gen K i, 0)).comp
    (ofFinsuppLinearEquiv K).symm.toLinearMap

theorem toVirasoroLieAlgebraLinear_def :
    toVirasoroLieAlgebraLinear K =
      (Finsupp.linearCombination K fun idx ↦
        match idx with
        | none => (-2 : K) • ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K)
        | some i => ofProd (FormalWitt.gelfandFuksTwoCocycle K) (-FormalWitt.gen K i, 0)).comp
        (ofFinsuppLinearEquiv K).symm.toLinearMap := by rfl

@[simp] theorem toVirasoroLieAlgebraLinear_central :
    toVirasoroLieAlgebraLinear K (central K) =
      (-2 : K) • ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K) := by
  simp [toVirasoroLieAlgebraLinear, central_def]

@[simp] theorem toVirasoroLieAlgebraLinear_gen (i : ℤ) :
    toVirasoroLieAlgebraLinear K (gen K i) =
      ofProd (FormalWitt.gelfandFuksTwoCocycle K) (-FormalWitt.gen K i, 0) := by
  simp [toVirasoroLieAlgebraLinear, gen_def]

private lemma choose_three_succ_cast (i : ℤ) :
    ((Ring.choose (i + 1) 3 : ℤ) : K) = ((i : K) ^ 3 - (i : K)) / 6 := by
  have h := (Ring.descPochhammer_eq_factorial_smul_choose (i + 1) 3).symm
  rw [descPochhammer_succ_right ℤ 2, descPochhammer_succ_right ℤ 1,
      descPochhammer_succ_right ℤ 0, descPochhammer_zero,
      show (Nat.factorial 3 : ℕ) = 6 from rfl] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, one_mul] at h
  have h2 : (2 : Polynomial ℤ).smeval (i + 1) = 2 := by
    rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, Polynomial.smeval_add, Polynomial.smeval_one]
    norm_num
  rw [h2] at h
  have h6int : (6 : ℤ) * Ring.choose (i + 1) 3 = i ^ 3 - i := by
    push_cast at h
    linarith
  have hcast : (6 : K) * ((Ring.choose (i + 1) 3 : ℤ) : K) = (i : K) ^ 3 - (i : K) := by
    exact_mod_cast h6int
  rw [eq_div_iff (by norm_num : (6 : K) ≠ 0)]
  linear_combination hcast

/-- `toVirasoroLieAlgebraLinear K` is injective. -/
theorem toVirasoroLieAlgebraLinear_injective :
    Function.Injective (toVirasoroLieAlgebraLinear K) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hsome : ∀ i : ℤ, x.toFinsupp (some i) = 0 := by
    intro i
    let coeffMap : VirasoroLieAlgebra K →ₗ[K] K :=
      { toFun w :=
          (ofTwoCocycle.proj (FormalWitt.gelfandFuksTwoCocycle K) w).toLaurent.coeff (i + 1)
        map_add' u v := by simp [FormalWitt.toLaurent_add, coeff_add]
        map_smul' r u := by simp [FormalWitt.toLaurent_smul, coeff_smul] }
    have hcomp : coeffMap.comp (toVirasoroLieAlgebraLinear K) = (basis K).coord (some i) := by
      refine (basis K).ext fun idx ↦ ?_
      cases idx with
      | none =>
        rw [basis_none, LinearMap.comp_apply, toVirasoroLieAlgebraLinear_central, map_smul,
          Module.Basis.coord_apply, basis_repr_apply, toFinsupp_central,
          Finsupp.single_eq_of_ne (Option.some_ne_none i)]
        have hproj0 :
            ofTwoCocycle.proj (FormalWitt.gelfandFuksTwoCocycle K)
              (ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K)) = 0 := by
          rw [ofTwoCocycle.proj_apply, ofTwoCocycle.ofProd_symm_centralElement]
        simp only [coeffMap, LinearMap.coe_mk, AddHom.coe_mk, hproj0,
          FormalWitt.toLaurent_zero, coeff_zero, smul_zero]
      | some j =>
        rw [basis_some, LinearMap.comp_apply, toVirasoroLieAlgebraLinear_gen,
          Module.Basis.coord_apply, basis_repr_apply, toFinsupp_gen]
        simp only [coeffMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ofTwoCocycle.proj_apply, Equiv.symm_apply_apply, FormalWitt.toLaurent_neg,
          FormalWitt.toLaurent_gen, neg_neg]
        by_cases hij : j = i
        · subst hij; simp
        · have hij' : i + 1 ≠ j + 1 := by omega
          have hopt : some i ≠ some j := fun h ↦ hij (Option.some.inj h).symm
          rw [coeff_single_of_ne hij', Finsupp.single_eq_of_ne hopt]
    have hval := LinearMap.congr_fun hcomp x
    rw [LinearMap.comp_apply, hx, map_zero, Module.Basis.coord_apply, basis_repr_apply] at hval
    exact hval.symm
  have hx_eq : x = x.toFinsupp none • central K := by
    ext idx
    cases idx with
    | none => simp
    | some i => simp [hsome i]
  have himg := hx
  rw [hx_eq, map_smul, toVirasoroLieAlgebraLinear_central, smul_smul] at himg
  have hne : ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K) ≠ 0 :=
    ofTwoCocycle.centralElement_ne_zero (FormalWitt.gelfandFuksTwoCocycle K)
  have hmul : x.toFinsupp none * (-2 : K) = 0 := by
    by_contra h0
    exact hne ((smul_eq_zero.mp himg).resolve_left h0)
  have hnone : x.toFinsupp none = 0 := (mul_eq_zero.mp hmul).resolve_right (by norm_num)
  rw [hx_eq, hnone, zero_smul]

/-- `toVirasoroLieAlgebraLinear K` intertwines `virasoroBracket K` with the Lie bracket on
`VirasoroLieAlgebra K`. -/
theorem toVirasoroLieAlgebraLinear_virasoroBracket (x y : VirasoroAlgebra K) :
    toVirasoroLieAlgebraLinear K (virasoroBracket K x y) =
      ⁅toVirasoroLieAlgebraLinear K x, toVirasoroLieAlgebraLinear K y⁆ := by
  have hx : x ∈ Submodule.span K (Set.range (basis K)) := by rw [(basis K).span_eq]; trivial
  have hy : y ∈ Submodule.span K (Set.range (basis K)) := by rw [(basis K).span_eq]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨idx₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨idx₂, rfl⟩
      rw [virasoroBracket_basis]
      cases idx₁ with
      | none =>
        rw [basisPair_def, map_zero, basis_none, toVirasoroLieAlgebraLinear_central]
        have hmem : (-2 : K) • ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K) ∈
            center K (ofTwoCocycle (FormalWitt.gelfandFuksTwoCocycle K)) :=
          Submodule.smul_mem _ (-2 : K)
            (ofTwoCocycle.centralElement_mem_center (FormalWitt.gelfandFuksTwoCocycle K))
        rw [← lie_skew ((-2 : K) • ofTwoCocycle.centralElement _),
          (LieModule.mem_maxTrivSubmodule K _ _ _).mp hmem _, neg_zero]
      | some i =>
        cases idx₂ with
        | none =>
          rw [basisPair_def, map_zero, basis_none, toVirasoroLieAlgebraLinear_central]
          have hmem : (-2 : K) • ofTwoCocycle.centralElement (FormalWitt.gelfandFuksTwoCocycle K) ∈
              center K (ofTwoCocycle (FormalWitt.gelfandFuksTwoCocycle K)) :=
            Submodule.smul_mem _ (-2 : K)
              (ofTwoCocycle.centralElement_mem_center (FormalWitt.gelfandFuksTwoCocycle K))
          exact ((LieModule.mem_maxTrivSubmodule K _ _ _).mp hmem _).symm
        | some j =>
          rw [basisPair_def, basis_some, basis_some, toVirasoroLieAlgebraLinear_gen,
            toVirasoroLieAlgebraLinear_gen, map_add, map_smul, toVirasoroLieAlgebraLinear_gen]
          simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, lie_zero, sub_zero, add_zero,
            neg_lie, lie_neg, neg_neg, FormalWitt.lie_gen]
          have hwitt : ((i - j : ℤ) • FormalWitt.gen K (i + j) : FormalWitt K) =
              ((j - i : ℤ) : K) • (-FormalWitt.gen K (i + j)) := by
            rw [smul_neg, ← Int.cast_smul_eq_zsmul K (i - j), ← neg_smul]
            congr 1; push_cast; ring
          rw [hwitt, ← of_smul, Prod.smul_mk, smul_zero]
          simp only [map_neg, LinearMap.neg_apply, neg_neg]
          have hcoc :
              ((FormalWitt.gelfandFuksTwoCocycle K :
                FormalWitt K →ₗ[K] FormalWitt K →ₗ[K] TrivialLieModule K (FormalWitt K) K)
                (FormalWitt.gen K i)) (FormalWitt.gen K j) =
              (TrivialLieModule.equiv K (FormalWitt K) K).symm
                (FormalWitt.gelfandFuksForm K (FormalWitt.gen K i) (FormalWitt.gen K j)) :=
            FormalWitt.gelfandFuksTwoCocycle_apply K (FormalWitt.gen K i) (FormalWitt.gen K j)
          rw [hcoc]
          by_cases hij : i + j = 0
          · rw [ite_eq_left hij, map_smul, toVirasoroLieAlgebraLinear_central,
              FormalWitt.gelfandFuksForm_gen_of_add_eq_zero hij, choose_three_succ_cast K i,
              smul_smul]
            conv_rhs =>
              rw [ofTwoCocycle.ofProd_eq_add_smul_centralElement, LinearEquiv.apply_symm_apply]
            congr 2; ring
          · rw [ite_eq_right hij, map_zero, add_zero, FormalWitt.gelfandFuksForm_gen,
              ite_eq_right hij, map_zero]
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, hu, hv, map_add, lie_add]
    · intro r u _ hu
      rw [map_smul, map_smul, hu, map_smul, lie_smul]
  · simp
  · intro u v _ _ hu hv
    rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, add_lie]
  · intro r u _ hu
    rw [map_smul, LinearMap.smul_apply, map_smul, hu, map_smul, smul_lie]

private lemma virasoroBracket_self (x : VirasoroAlgebra K) :
    virasoroBracket K x x = 0 :=
  toVirasoroLieAlgebraLinear_injective K <| by
    rw [map_zero]
    exact (toVirasoroLieAlgebraLinear_virasoroBracket K x x).trans (lie_self _)

private lemma virasoroBracket_leibniz (x y z : VirasoroAlgebra K) :
    virasoroBracket K x (virasoroBracket K y z) =
      virasoroBracket K (virasoroBracket K x y) z +
        virasoroBracket K y (virasoroBracket K x z) :=
  toVirasoroLieAlgebraLinear_injective K <| by
    rw [map_add]
    simp_rw [toVirasoroLieAlgebraLinear_virasoroBracket]
    exact leibniz_lie (toVirasoroLieAlgebraLinear K x)
      (toVirasoroLieAlgebraLinear K y) (toVirasoroLieAlgebraLinear K z)

/-- Lie ring structure on `VirasoroAlgebra K`, pulled back along the injective embedding into
`VirasoroLieAlgebra K`. -/
noncomputable instance instLieRing : LieRing (VirasoroAlgebra K) where
  bracket x y := virasoroBracket K x y
  add_lie x y z := by rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (virasoroBracket K x) y z
  lie_self x := by exact virasoroBracket_self K x
  leibniz_lie x y z := by exact virasoroBracket_leibniz K x y z

/-- `K`-Lie algebra structure on `VirasoroAlgebra K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (VirasoroAlgebra K) where
  lie_smul r x y := map_smul (virasoroBracket K x) r y

/-- Injective `K`-Lie algebra embedding of `VirasoroAlgebra K` into `VirasoroLieAlgebra K`. -/
noncomputable def toVirasoroLieAlgebra : VirasoroAlgebra K →ₗ⁅K⁆ VirasoroLieAlgebra K where
  __ := toVirasoroLieAlgebraLinear K
  map_lie' {x y} := toVirasoroLieAlgebraLinear_virasoroBracket K x y

theorem toVirasoroLieAlgebra_def (x : VirasoroAlgebra K) :
    toVirasoroLieAlgebra K x = toVirasoroLieAlgebraLinear K x := by rfl

/-- `toVirasoroLieAlgebra K` is injective. -/
theorem toVirasoroLieAlgebra_injective : Function.Injective (toVirasoroLieAlgebra K) := by
  exact toVirasoroLieAlgebraLinear_injective K

variable {K}

/-- `central K` commutes with every element on the left. -/
@[simp] theorem lie_central_left (x : VirasoroAlgebra K) : ⁅central K, x⁆ = 0 := by
  change virasoroBracket K (central K) x = 0
  have h0 : virasoroBracket K (central K) = 0 :=
    (basis K).ext fun idx ↦ by rw [← basis_none, virasoroBracket_basis, basisPair_def]; rfl
  rw [h0, LinearMap.zero_apply]

/-- `central K` commutes with every element on the right. -/
@[simp] theorem lie_central_right (x : VirasoroAlgebra K) : ⁅x, central K⁆ = 0 := by
  rw [← lie_skew x (central K), lie_central_left, neg_zero]

/-- Defining Virasoro commutation relation
`⁅l_i, l_j⁆ = (j - i) • l_{i+j} + δ_{i,-j} ((i^3 - i) / 12) • c`. -/
@[simp] theorem lie_gen_gen (i j : ℤ) :
    ⁅gen K i, gen K j⁆ =
      ((j - i : ℤ) : K) • gen K (i + j) +
        if i + j = 0 then (((i : K) ^ 3 - (i : K)) / 12) • central K else 0 := by
  change virasoroBracket K (gen K i) (gen K j) = _
  rw [← basis_some, ← basis_some, virasoroBracket_basis, basisPair_def]

theorem lie_gen_gen_of_add_ne_zero {i j : ℤ} (h : i + j ≠ 0) :
    ⁅gen K i, gen K j⁆ = ((j - i : ℤ) : K) • gen K (i + j) := by
  rw [lie_gen_gen, ite_eq_right h, add_zero]

theorem lie_gen_neg_gen (i : ℤ) :
    ⁅gen K i, gen K (-i)⁆ =
      ((-2 * i : ℤ) : K) • gen K 0 + (((i : K) ^ 3 - (i : K)) / 12) • central K := by
  rw [lie_gen_gen, ite_eq_left (add_neg_cancel i), add_neg_cancel]
  have hcoef : (-i - i : ℤ) = -2 * i := by omega
  rw [hcoef]

/-- `central K` belongs to the center of `VirasoroAlgebra K`. -/
theorem central_mem_center : central K ∈ center K (VirasoroAlgebra K) :=
  (LieModule.mem_maxTrivSubmodule K (VirasoroAlgebra K) (VirasoroAlgebra K) (central K)).mpr
    fun x ↦ lie_central_right x

variable (K) in
/-- The center of `VirasoroAlgebra K` is one-dimensional and spanned by `central K`. -/
theorem center_toSubmodule_eq_span_central :
    (center K (VirasoroAlgebra K) : Submodule K (VirasoroAlgebra K)) =
      Submodule.span K {central K} := by
  apply le_antisymm
  · intro x hx
    have hx' : ∀ y : VirasoroAlgebra K, ⁅y, x⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule K (VirasoroAlgebra K) (VirasoroAlgebra K) x).mp hx
    have hsome : ∀ i : ℤ, x.toFinsupp (some i) = 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hlin : ((basis K).coord (some 1)).comp
            (LieModule.toEnd K (VirasoroAlgebra K) (VirasoroAlgebra K) (gen K 1)) =
            -(basis K).coord (some 0) := by
          refine (basis K).ext fun idx ↦ ?_
          cases idx with
          | none => simp
          | some j =>
            simp only [basis_some, LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_gen_gen,
              map_add, map_smul, LinearMap.neg_apply, Module.Basis.coord_apply, basis_repr_apply,
              toFinsupp_gen, smul_eq_mul]
            split_ifs with h1j
            · obtain rfl : j = -1 := by omega
              simp
            · by_cases hj0 : j = 0
              · subst hj0; simp
              · have h1 : some (1 : ℤ) ≠ some (1 + j) :=
                  fun h ↦ hj0 (by have := Option.some.inj h; omega)
                have h2 : some (0 : ℤ) ≠ some j := fun h ↦ hj0 (Option.some.inj h).symm
                simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
        have hval := LinearMap.congr_fun hlin x
        simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, hx' (gen K 1), map_zero,
          LinearMap.neg_apply, Module.Basis.coord_apply, basis_repr_apply, zero_eq_neg] at hval
        exact hval
      · have hlin : ((basis K).coord (some i)).comp
            (LieModule.toEnd K (VirasoroAlgebra K) (VirasoroAlgebra K) (gen K 0)) =
            ((i : ℤ) : K) • (basis K).coord (some i) := by
          refine (basis K).ext fun idx ↦ ?_
          cases idx with
          | none => simp
          | some j =>
            simp only [basis_some, LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_gen_gen,
              zero_add, sub_zero, map_add, map_smul, LinearMap.smul_apply,
              Module.Basis.coord_apply, basis_repr_apply, toFinsupp_gen, smul_eq_mul]
            split_ifs with hj0
            · subst hj0
              have hi_ne : some i ≠ some (0 : ℤ) := fun h ↦ hi0 (Option.some.inj h)
              simp [Finsupp.single_eq_of_ne hi_ne]
            · by_cases hij : j = i
              · subst hij; simp
              · have hne : some i ≠ some j := fun h ↦ hij (Option.some.inj h).symm
                simp [Finsupp.single_eq_of_ne hne]
        have hval := LinearMap.congr_fun hlin x
        simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, hx' (gen K 0), map_zero,
          LinearMap.smul_apply, Module.Basis.coord_apply, basis_repr_apply, smul_eq_mul] at hval
        exact (mul_eq_zero.mp hval.symm).resolve_left (Int.cast_ne_zero.mpr hi0)
    have hx_eq : x = x.toFinsupp none • central K := by
      ext idx
      cases idx with
      | none => simp
      | some i => simp [hsome i]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact central_mem_center

end LieBracket

end VirasoroAlgebra
