module

public import PaperLib.Algebra.Quandle.Symmetric.Basic
public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.Subrack
public import PaperLib.Algebra.Quandle.HomQuandle
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Group

/-!
# Rack Antiautomorphisms, Good Involutions, and Symmetric Racks

Develops rack antiautomorphisms (`Rack.IsAntiAut`, `Rack.Anti`, `Rack.IsSelfDual`), good
involutions (`Rack.Good`, extending `PaperLib.Algebra.Quandle.Symmetric.Basic`),
the two-of-three and Kamada--Oshiro
characterizations, cardinality and faithfulness bounds, characterizations on conjugation, core,
and generalized Alexander quandles (Taniguchi's theorem), the symmetric-rack category
(`SymmetricRack`, `SymmetricRackHom`, `SymmetricRackEquiv`), and open conjecture predicates.
-/

public section

open scoped Quandles

universe u v w

/-! ### Rack Antiautomorphisms and Opposite-Rack Duality -/

namespace Rack
section AntiAut
variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

/-- A map `ρ : R → R` is a rack antiautomorphism if `ρ (x ◃ y) = ρ x ◃⁻¹ ρ y`. -/
def IsAntiAut (ρ : R → R) : Prop := ∀ x y : R, ρ (x ◃ y) = ρ x ◃⁻¹ ρ y

/-- Definitional unfolding of `Rack.IsAntiAut`. -/
theorem isAntiAut_def (ρ : R → R) :
    IsAntiAut (R := R) ρ = ∀ x y : R, ρ (x ◃ y) = ρ x ◃⁻¹ ρ y := by rfl

/-- Characterization of `Rack.IsAntiAut`. -/
@[simp, grind =] theorem isAntiAut_iff {ρ : R → R} :
    IsAntiAut (R := R) ρ ↔ ∀ x y : R, ρ (x ◃ y) = ρ x ◃⁻¹ ρ y := by exact Iff.rfl

/-- An antiautomorphism sends `x ◃ y` to `ρ x ◃⁻¹ ρ y`. -/
theorem IsAntiAut.map_act {ρ : R → R} (h : IsAntiAut (R := R) ρ) (x y : R) :
    ρ (x ◃ y) = ρ x ◃⁻¹ ρ y := h x y

/-- Every rack antiautomorphism satisfies `ρ (x ◃⁻¹ y) = ρ x ◃ ρ y`. -/
theorem IsAntiAut.map_invAct {ρ : R → R} (h : IsAntiAut (R := R) ρ) (x y : R) :
    ρ (x ◃⁻¹ y) = ρ x ◃ ρ y := by
  have hact := h x (x ◃⁻¹ y); rw [act_invAct_eq] at hact; rw [hact, act_invAct_eq]

/-- A map `ρ : R → R` is a rack antiautomorphism iff `ρ (x ◃⁻¹ y) = ρ x ◃ ρ y`. -/
theorem isAntiAut_iff_invAct {ρ : R → R} :
    IsAntiAut (R := R) ρ ↔ ∀ x y : R, ρ (x ◃⁻¹ y) = ρ x ◃ ρ y := by
  refine ⟨fun h ↦ h.map_invAct, fun h x y ↦ ?_⟩
  have hinv := h x (x ◃ y); rw [invAct_act_eq] at hinv; rw [hinv, invAct_act_eq]

variable (R) in
/-- The set of rack antiautomorphisms of `R` inside `Equiv.Perm R`. -/
def Anti : Set (Equiv.Perm R) := {ρ : Equiv.Perm R | IsAntiAut (R := R) ρ}

variable (R) in
/-- Definitional unfolding of `Rack.Anti`. -/
theorem anti_def : Anti R = {ρ : Equiv.Perm R | IsAntiAut (R := R) ρ} := by rfl

/-- Membership characterization for `Rack.Anti R`. -/
@[simp, grind =] theorem mem_anti_iff {ρ : Equiv.Perm R} :
    ρ ∈ Anti R ↔ IsAntiAut (R := R) ρ := by exact Iff.rfl

variable (R) in
/-- Bijection between `Rack.Anti R` and shelf isomorphisms `R ≃◃ Rᵐᵒᵖ`. -/
def antiEquivOpposite : Anti R ≃ (R ≃◃ Rᵐᵒᵖ) where
  toFun ρ :=
    { toFun := fun x ↦ MulOpposite.op (ρ.1 x), invFun := fun y ↦ ρ.1.symm (MulOpposite.unop y)
      left_inv := fun x ↦ ρ.1.symm_apply_apply x
      right_inv := fun y ↦ MulOpposite.rec' (fun x ↦ congrArg _ (ρ.1.apply_symm_apply x)) y
      map_act' := fun {x y} ↦ by rw [op_act_op_eq, ρ.2.map_act] }
  invFun e :=
    ⟨{ toFun := fun x ↦ MulOpposite.unop (e x), invFun := fun y ↦ e.symm (MulOpposite.op y)
       left_inv := fun x ↦ by dsimp only; rw [MulOpposite.op_unop, e.symm_apply_apply]
       right_inv := fun y ↦ by dsimp only; rw [e.apply_symm_apply, MulOpposite.unop_op] },
     fun x y ↦ by
       have hact := congrArg MulOpposite.unop (e.map_act x y)
       have hL : e x ◃ e y = MulOpposite.op (MulOpposite.unop (e x) ◃⁻¹ MulOpposite.unop (e y)) :=
         by rw [← op_act_op_eq, MulOpposite.op_unop, MulOpposite.op_unop]
       rwa [hL, MulOpposite.unop_op] at hact⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := ShelfEquiv.ext fun _ ↦ MulOpposite.op_unop _

/-- Evaluation of `Rack.antiEquivOpposite R`. -/
@[simp, grind =] theorem antiEquivOpposite_apply (ρ : Anti R) (x : R) :
    antiEquivOpposite R ρ x = MulOpposite.op (ρ.1 x) := by rfl

/-- Evaluation of `(Rack.antiEquivOpposite R).symm`. -/
@[simp, grind =] theorem antiEquivOpposite_symm_apply (e : R ≃◃ Rᵐᵒᵖ) (x : R) :
    ((antiEquivOpposite R).symm e).1 x = MulOpposite.unop (e x) := by rfl

variable (R) in
/-- A rack `R` is self-dual if `Rack.Anti R` is nonempty. -/
def IsSelfDual : Prop := (Anti R).Nonempty

variable (R) in
/-- Definitional unfolding of `Rack.IsSelfDual`. -/
theorem isSelfDual_def : IsSelfDual R = (Anti R).Nonempty := by rfl

/-- Characterization of `Rack.IsSelfDual R`. -/
@[simp, grind =] theorem isSelfDual_iff :
    IsSelfDual R ↔ ∃ ρ : Equiv.Perm R, IsAntiAut (R := R) ρ := by exact Iff.rfl

/-- A rack `R` is self-dual iff it is isomorphic to `Rᵐᵒᵖ`. -/
theorem isSelfDual_iff_nonempty_equiv_opposite : IsSelfDual R ↔ Nonempty (R ≃◃ Rᵐᵒᵖ) :=
  ⟨fun ⟨ρ, hρ⟩ ↦ ⟨antiEquivOpposite R ⟨ρ, hρ⟩⟩,
    fun ⟨e⟩ ↦ ⟨_, ((antiEquivOpposite R).symm e).2⟩⟩

/-- Conjugation transfer of `Rack.Anti` along `e : R₁ ≃◃ R₂`. -/
def antiCongr (e : R₁ ≃◃ R₂) : Anti R₁ ≃ Anti R₂ where
  toFun ρ := ⟨e.toEquiv.permCongr ρ.1, fun x y ↦ by
    simp only [Equiv.permCongr_apply, ShelfEquiv.toEquiv_eq_coe, ShelfEquiv.coe_toEquiv,
      ShelfEquiv.coe_toEquiv_symm]
    rw [e.symm.map_act, ρ.2.map_act, e.map_invAct]⟩
  invFun σ := ⟨e.toEquiv.symm.permCongr σ.1, fun x y ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, ShelfEquiv.toEquiv_eq_coe,
      ShelfEquiv.coe_toEquiv, ShelfEquiv.coe_toEquiv_symm]
    rw [e.map_act, σ.2.map_act, e.symm.map_invAct]⟩
  left_inv ρ := Subtype.ext (e.toEquiv.permCongr.symm_apply_apply ρ.1)
  right_inv σ := Subtype.ext (e.toEquiv.permCongr.apply_symm_apply σ.1)

/-- Evaluation of `Rack.antiCongr e`. -/
@[simp, grind =] theorem antiCongr_apply (e : R₁ ≃◃ R₂) (ρ : Anti R₁) :
    (antiCongr e ρ).1 = e.toEquiv.permCongr ρ.1 := by rfl

/-- Evaluation of `(Rack.antiCongr e).symm`. -/
@[simp, grind =] theorem antiCongr_symm_apply (e : R₁ ≃◃ R₂) (σ : Anti R₂) :
    ((antiCongr e).symm σ).1 = e.toEquiv.symm.permCongr σ.1 := by rfl

/-- Self-duality is invariant under rack isomorphism. -/
theorem isSelfDual_congr (e : R₁ ≃◃ R₂) : IsSelfDual R₁ ↔ IsSelfDual R₂ :=
  ⟨fun ⟨ρ, hρ⟩ ↦ ⟨_, (antiCongr e ⟨ρ, hρ⟩).2⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨_, ((antiCongr e).symm ⟨σ, hσ⟩).2⟩⟩

/-- Composition of two rack antiautomorphisms is a rack automorphism. -/
def autOfAntiMul {ρ₁ ρ₂ : Equiv.Perm R} (h₁ : ρ₁ ∈ Anti R) (h₂ : ρ₂ ∈ Anti R) : R ≃◃ R where
  toEquiv := ρ₁ * ρ₂
  map_act' {x y} := by
    change ρ₁ (ρ₂ (x ◃ y)) = ρ₁ (ρ₂ x) ◃ ρ₁ (ρ₂ y); rw [h₂.map_act, h₁.map_invAct]

/-- Evaluation of `Rack.autOfAntiMul`. -/
@[simp, grind =] theorem autOfAntiMul_apply {ρ₁ ρ₂ : Equiv.Perm R}
    (h₁ : ρ₁ ∈ Anti R) (h₂ : ρ₂ ∈ Anti R) (x : R) : autOfAntiMul h₁ h₂ x = ρ₁ (ρ₂ x) := by rfl

/-- Underlying permutation of `Rack.autOfAntiMul h₁ h₂`. -/
@[simp] theorem toPermHom_autOfAntiMul {ρ₁ ρ₂ : Equiv.Perm R}
    (h₁ : ρ₁ ∈ Anti R) (h₂ : ρ₂ ∈ Anti R) :
    ShelfEquiv.toPermHom R (autOfAntiMul h₁ h₂) = ρ₁ * ρ₂ := by rfl

/-- Right-composing an antiautomorphism with an automorphism yields an antiautomorphism. -/
theorem mul_aut_mem_anti {ρ : Equiv.Perm R} (hρ : ρ ∈ Anti R) (φ : R ≃◃ R) :
    ρ * ShelfEquiv.toPermHom R φ ∈ Anti R := fun x y ↦ by
  change ρ (φ (x ◃ y)) = ρ (φ x) ◃⁻¹ ρ (φ y); rw [φ.map_act, hρ.map_act]

/-- Left-composing an antiautomorphism with an automorphism yields an antiautomorphism. -/
theorem aut_mul_mem_anti (φ : R ≃◃ R) {ρ : Equiv.Perm R} (hρ : ρ ∈ Anti R) :
    ShelfEquiv.toPermHom R φ * ρ ∈ Anti R := fun x y ↦ by
  change φ (ρ (x ◃ y)) = φ (ρ x) ◃⁻¹ φ (ρ y); rw [hρ.map_act, φ.map_invAct]

/-- The inverse permutation of a rack antiautomorphism is a rack antiautomorphism. -/
theorem inv_mem_anti {ρ : Equiv.Perm R} (hρ : ρ ∈ Anti R) : ρ⁻¹ ∈ Anti R := fun x y ↦ by
  apply ρ.injective; change ρ (ρ.symm (x ◃ y)) = ρ (ρ.symm x ◃⁻¹ ρ.symm y)
  rw [ρ.apply_symm_apply, hρ.map_invAct, ρ.apply_symm_apply, ρ.apply_symm_apply]

/-- A base antiautomorphism `ι ∈ Anti R` identifies `R ≃◃ R` with `Anti R`. -/
def autEquivAnti {ι : Equiv.Perm R} (hι : ι ∈ Anti R) : (R ≃◃ R) ≃ Anti R where
  toFun φ := ⟨ι * ShelfEquiv.toPermHom R φ, mul_aut_mem_anti hι φ⟩
  invFun ρ := autOfAntiMul (inv_mem_anti hι) ρ.2
  left_inv φ := ShelfEquiv.toPermHom_injective R <| by simp
  right_inv ρ := Subtype.ext <| by simp

/-- Evaluation of `Rack.autEquivAnti hι`. -/
@[simp, grind =] theorem autEquivAnti_apply {ι : Equiv.Perm R} (hι : ι ∈ Anti R) (φ : R ≃◃ R) :
    (autEquivAnti hι φ).1 = ι * ShelfEquiv.toPermHom R φ := by rfl

/-- Evaluation of `(Rack.autEquivAnti hι).symm`. -/
@[simp, grind =] theorem autEquivAnti_symm_apply {ι : Equiv.Perm R} (hι : ι ∈ Anti R)
    (ρ : Anti R) : ShelfEquiv.toPermHom R ((autEquivAnti hι).symm ρ) = ι⁻¹ * ρ.1 := by rfl

/-- A rack `R` is involutory iff `1 : Equiv.Perm R` is an antiautomorphism. -/
theorem isInvolutory_iff_one_mem_anti : IsInvolutory R ↔ (1 : Equiv.Perm R) ∈ Anti R := by
  rw [isInvolutory_iff_invAct_eq_act, mem_anti_iff, isAntiAut_iff]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

/-- In an involutory rack, `Anti R` coincides with `Set.range (ShelfEquiv.toPermHom R)`. -/
theorem anti_eq_range_toPermHom_of_isInvolutory (h : IsInvolutory R) :
    Anti R = Set.range (ShelfEquiv.toPermHom R) := by
  have h1 : (1 : Equiv.Perm R) ∈ Anti R := isInvolutory_iff_one_mem_anti.mp h
  ext ρ; refine ⟨fun hρ ↦ ⟨autOfAntiMul h1 hρ, by simp⟩, ?_⟩
  rintro ⟨φ, rfl⟩; simpa using mul_aut_mem_anti h1 φ
end AntiAut
end Rack

namespace Quandle
/-- Group inversion `Equiv.inv G` is a rack antiautomorphism of `Quandle.Conj G`. -/
theorem inv_mem_anti_conj (G : Type*) [Group G] :
    (Equiv.inv G : Equiv.Perm (Conj G)) ∈ Rack.Anti (Conj G) := fun x y ↦ by
  simp only [Equiv.inv_apply, conj_act_eq_conj, conj_invAct_eq]; group

/-- Inversion permutation on an inversion-closed subquandle `U : Subquandle (Conj G)`. -/
def subquandleInvPerm {G : Type*} [Group G] (U : Subquandle (Conj G))
    (hinv : ∀ x ∈ U, ((x : G)⁻¹ : Conj G) ∈ U) : Equiv.Perm U where
  toFun x := ⟨((x.1 : G)⁻¹ : Conj G), hinv x.1 x.2⟩
  invFun x := ⟨((x.1 : G)⁻¹ : Conj G), hinv x.1 x.2⟩
  left_inv x := Subtype.ext (inv_inv (x.1 : G))
  right_inv x := Subtype.ext (inv_inv (x.1 : G))

/-- Evaluation of `Quandle.subquandleInvPerm`. -/
@[simp, grind =] theorem subquandleInvPerm_apply {G : Type*} [Group G]
    (U : Subquandle (Conj G)) (hinv : ∀ x ∈ U, ((x : G)⁻¹ : Conj G) ∈ U) (x : U) :
    ((subquandleInvPerm U hinv x : U) : Conj G) = ((x.1 : G)⁻¹ : Conj G) := by rfl

/-- `Quandle.subquandleInvPerm` is involutive. -/
theorem subquandleInvPerm_involutive {G : Type*} [Group G]
    (U : Subquandle (Conj G)) (hinv : ∀ x ∈ U, ((x : G)⁻¹ : Conj G) ∈ U) :
    Function.Involutive (subquandleInvPerm U hinv) := fun x ↦ Subtype.ext (inv_inv (x.1 : G))

/-- Inversion on an inversion-closed subquandle of `Conj G` is an antiautomorphism. -/
theorem subquandleInvPerm_mem_anti {G : Type*} [Group G]
    (U : Subquandle (Conj G)) (hinv : ∀ x ∈ U, ((x : G)⁻¹ : Conj G) ∈ U) :
    subquandleInvPerm U hinv ∈ Rack.Anti U := fun x y ↦ Subtype.ext <| by
  rw [subquandleInvPerm_apply, Subrack.coe_act, Subrack.coe_invAct, subquandleInvPerm_apply,
    subquandleInvPerm_apply, conj_act_eq_conj, conj_invAct_eq]; group
end Quandle

/-! ### Good Involutions and Kamada--Oshiro Characterizations -/

namespace Rack
section Good
variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]


variable (R) in
/-- The set of good involutions of `R` inside `Equiv.Perm R`. -/
def Good : Set (Equiv.Perm R) := {ρ : Equiv.Perm R | IsGoodInvolution (R := R) ρ}

variable (R) in
/-- Definitional unfolding of `Rack.Good`. -/
theorem good_def : Good R = {ρ : Equiv.Perm R | IsGoodInvolution (R := R) ρ} := by rfl

/-- Membership characterization for `Rack.Good R`. -/
@[simp, grind =] theorem mem_good_iff {ρ : Equiv.Perm R} :
    ρ ∈ Good R ↔ IsGoodInvolution (R := R) ρ := by exact Iff.rfl

private theorem perm_involutive_iff_sq_eq_one {α : Type*} (ρ : Equiv.Perm α) :
    Function.Involutive ρ ↔ ρ ^ 2 = 1 := by
  simp only [Function.Involutive, sq, Equiv.ext_iff, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]

/-- A permutation `ρ` is a good involution iff `ρ ^ 2 = 1` and both action identities hold. -/
theorem isGoodInvolution_iff_sq_eq_one (ρ : Equiv.Perm R) :
    IsGoodInvolution (R := R) ρ ↔
      ρ ^ 2 = 1 ∧ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y) ∧ (∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) := by
  rw [isGoodInvolution_iff, ← perm_involutive_iff_sq_eq_one ρ]
  exact and_congr Iff.rfl
    ⟨fun ⟨h2, h3⟩ ↦ ⟨fun x y ↦ h2 y x, fun x y ↦ h3 y x⟩,
     fun ⟨h2, h3⟩ ↦ ⟨fun x y ↦ h2 y x, fun x y ↦ h3 y x⟩⟩

/-- Commuting with right actions characterizes the centralizer of `{act' x | x : R}`. -/
theorem mem_centralizer_range_act'_iff (ρ : Equiv.Perm R) :
    ρ ∈ Subgroup.centralizer (Set.range (act' : R → Equiv.Perm R)) ↔
      ∀ x y : R, ρ (x ◃ y) = x ◃ ρ y := by
  rw [Subgroup.mem_centralizer_iff]
  refine ⟨fun h x y ↦ ?_, fun h f hf ↦ ?_⟩
  · have hx := Equiv.congr_fun (h (act' x) ⟨x, rfl⟩) y
    simpa [Equiv.Perm.mul_apply, act'_apply] using hx.symm
  · obtain ⟨x, rfl⟩ := hf; ext y; exact (h x y).symm

/-- Commuting with right actions is equivalent to commuting with `Rack.innerAutSubgroup R`. -/
theorem commute_innerAut_iff (ρ : Equiv.Perm R) :
    (∀ g ∈ innerAutSubgroup R, Commute ρ (ShelfEquiv.toPermHom R g)) ↔
      ∀ x y : R, ρ (x ◃ y) = x ◃ ρ y := by
  refine ⟨fun h x y ↦ ?_, fun h g hg ↦ ?_⟩
  · have hx := Equiv.congr_fun (h (innerAut x) (innerAut_mem_innerAutSubgroup x)).eq y
    simpa [Equiv.Perm.mul_apply, ShelfEquiv.toPermHom_apply, innerAut_apply] using hx
  · rw [innerAutSubgroup_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu => obtain ⟨x, rfl⟩ := hu; ext y; exact h x y
    | one => simp
    | mul u v _ _ ihu ihv => rw [map_mul]; exact ihu.mul_right ihv
    | inv u _ ihu => rw [map_inv]; exact ihu.inv_right

/-- An automorphism `φ : R ≃◃ R` centralizes `Rack.innerAutSubgroup R` iff
`φ (x ◃ y) = x ◃ φ y` for all `x y : R`. -/
theorem mem_centralizer_innerAutSubgroup_iff (φ : R ≃◃ R) :
    φ ∈ Subgroup.centralizer (innerAutSubgroup R : Set (R ≃◃ R)) ↔
      ∀ x y : R, φ (x ◃ y) = x ◃ φ y := by
  rw [Subgroup.mem_centralizer_iff]
  refine ⟨fun h x y ↦ ?_, fun h g hg ↦ ?_⟩
  · have hx := ShelfEquiv.ext_iff.mp (h (innerAut x) (innerAut_mem_innerAutSubgroup x)) y
    simpa [ShelfEquiv.mul_apply, innerAut_apply] using hx.symm
  · rw [SetLike.mem_coe, innerAutSubgroup_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu => obtain ⟨x, rfl⟩ := hu; ext y; exact (h x y).symm
    | one => simp
    | mul u v _ _ ihu ihv =>
      calc u * v * φ = u * (v * φ) := mul_assoc _ _ _
        _ = u * (φ * v) := by rw [ihv]
        _ = (u * φ) * v := (mul_assoc _ _ _).symm
        _ = φ * (u * v) := by rw [ihu, mul_assoc]
    | inv u _ ihu => exact (Commute.inv_left (show Commute u φ from ihu)).eq

private theorem act_left_inv_of_act_left {ρ : R → R} (h : ∀ x y : R, ρ x ◃ y = x ◃⁻¹ y)
    (x y : R) : ρ x ◃⁻¹ y = x ◃ y := by
  apply (left_cancel (ρ x)).mp; rw [act_invAct_eq, h x (x ◃ y), invAct_act_eq]

/-- **Two-of-three rule**: for `ρ : Equiv.Perm R`, any two of `∀ x y, ρ x ◃ y = x ◃⁻¹ y`,
`∀ x y, ρ (x ◃ y) = x ◃ ρ y`, and `ρ ∈ Anti R` imply all three. -/
theorem isGoodInvolution_two_of_three (ρ : Equiv.Perm R)
    (h : ((∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∧ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y)) ∨
      ((∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∧ ρ ∈ Anti R) ∨
      ((∀ x y : R, ρ (x ◃ y) = x ◃ ρ y) ∧ ρ ∈ Anti R)) :
    (∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∧ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y) ∧ ρ ∈ Anti R := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact ⟨h1, h2, fun x y ↦ by rw [h2 x y, ← act_left_inv_of_act_left h1 x (ρ y)]⟩
  · exact ⟨h1, fun x y ↦ by rw [h3.map_act x y, act_left_inv_of_act_left h1 x (ρ y)], h3⟩
  · refine ⟨fun x y ↦ ?_, h2, h3⟩
    have hinv : ∀ u v : R, ρ u ◃⁻¹ v = u ◃ v := fun u v ↦ by
      rw [← ρ.apply_symm_apply v, ← h3.map_act, h2, ρ.apply_symm_apply]
    apply (left_cancel x).mp; rw [act_invAct_eq, ← hinv x (ρ x ◃ y), invAct_act_eq]

/-- An involutive permutation `ρ` is good iff `ρ ∈ Anti R` and one action identity holds. -/
theorem good_iff_mem_anti_and_act {ρ : Equiv.Perm R} (hinv : Function.Involutive ρ) :
    ρ ∈ Good R ↔
      ρ ∈ Anti R ∧ ((∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∨ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y)) := by
  refine ⟨fun h ↦ ⟨(isGoodInvolution_two_of_three ρ (.inl
      ⟨fun x y ↦ h.symm_act_eq_invAct y x, fun x y ↦ h.symm_act y x⟩)).2.2,
      .inl fun x y ↦ h.symm_act_eq_invAct y x⟩,
    fun ⟨hanti, hact⟩ ↦ ?_⟩
  rcases hact with h1 | h2
  · have h2 := (isGoodInvolution_two_of_three ρ (.inr (.inl ⟨h1, hanti⟩))).2.1
    exact ⟨hinv, fun x y ↦ h2 y x, fun x y ↦ h1 y x⟩
  · have h1 := (isGoodInvolution_two_of_three ρ (.inr (.inr ⟨h2, hanti⟩))).1
    exact ⟨hinv, fun x y ↦ h2 y x, fun x y ↦ h1 y x⟩

/-- Characterization of `ρ ∈ Rack.Good R` via `ρ ^ 2 = 1`, `ρ ∈ Anti R`, and one identity. -/
theorem good_iff_sq_eq_one_and_mem_anti_and_act (ρ : Equiv.Perm R) :
    ρ ∈ Good R ↔ ρ ^ 2 = 1 ∧ ρ ∈ Anti R ∧
      ((∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∨ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y)) :=
  ⟨fun h ↦ ⟨(perm_involutive_iff_sq_eq_one ρ).mp h.1,
      ((good_iff_mem_anti_and_act h.1).mp h).1, .inl fun x y ↦ h.symm_act_eq_invAct y x⟩,
    fun ⟨hsq, hanti, hact⟩ ↦
      (good_iff_mem_anti_and_act ((perm_involutive_iff_sq_eq_one ρ).mpr hsq)).mpr ⟨hanti, hact⟩⟩

/-- Every good involution is a rack antiautomorphism. -/
theorem good_subset_anti : Good R ⊆ Anti R := fun _ hρ ↦
  (good_iff_mem_anti_and_act hρ.1).mp hρ |>.1

/-- A non-self-dual rack has no good involutions. -/
theorem good_eq_empty_of_not_isSelfDual (h : ¬ IsSelfDual R) : Good R = ∅ :=
  Set.eq_empty_of_forall_notMem fun ρ hρ ↦ h ⟨ρ, good_subset_anti hρ⟩

private theorem permCongr_isGood (e : R₁ ≃◃ R₂) {ρ : Equiv.Perm R₁} (hρ : ρ ∈ Good R₁) :
    e.toEquiv.permCongr ρ ∈ Good R₂ :=
  ⟨fun y ↦ by simp [Equiv.permCongr_apply, hρ.1 (e.symm y)],
   fun x y ↦ by
     simp only [Equiv.permCongr_apply, ShelfEquiv.toEquiv_eq_coe, ShelfEquiv.coe_toEquiv,
       ShelfEquiv.coe_toEquiv_symm]
     rw [e.symm.map_act, hρ.symm_act, e.map_act, e.apply_symm_apply],
   fun x y ↦ by
     simp only [Equiv.permCongr_apply, ShelfEquiv.toEquiv_eq_coe, ShelfEquiv.coe_toEquiv,
       ShelfEquiv.coe_toEquiv_symm]
     rw [← e.apply_symm_apply x, ← e.map_act, hρ.symm_act_eq_invAct, e.map_invAct,
       e.apply_symm_apply]⟩

/-- Conjugation transfer of `Rack.Good` along `e : R₁ ≃◃ R₂`. -/
def goodCongr (e : R₁ ≃◃ R₂) : Good R₁ ≃ Good R₂ where
  toFun ρ := ⟨e.toEquiv.permCongr ρ.1, permCongr_isGood e ρ.2⟩
  invFun σ := ⟨e.toEquiv.symm.permCongr σ.1, by
    change e.symm.toEquiv.permCongr σ.1 ∈ Good R₁
    exact permCongr_isGood e.symm σ.2⟩
  left_inv ρ := Subtype.ext (e.toEquiv.permCongr.symm_apply_apply ρ.1)
  right_inv σ := Subtype.ext (e.toEquiv.permCongr.apply_symm_apply σ.1)

/-- Evaluation of `Rack.goodCongr e`. -/
@[simp, grind =] theorem goodCongr_apply (e : R₁ ≃◃ R₂) (ρ : Good R₁) :
    (goodCongr e ρ).1 = e.toEquiv.permCongr ρ.1 := by rfl

/-- Evaluation of `(Rack.goodCongr e).symm`. -/
@[simp, grind =] theorem goodCongr_symm_apply (e : R₁ ≃◃ R₂) (σ : Good R₂) :
    ((goodCongr e).symm σ).1 = e.toEquiv.symm.permCongr σ.1 := by rfl

/-- Relative to `ι ∈ Anti R`, `ρ ∈ Good R` iff `ρ ^ 2 = 1`, `ρ = ι * toPermHom R φ`, and one
compatibility identity holds. -/
theorem good_iff_exists_anti_factor {ι : Equiv.Perm R} (hι : ι ∈ Anti R) (ρ : Equiv.Perm R) :
    ρ ∈ Good R ↔
      ρ ^ 2 = 1 ∧ ∃ φ : R ≃◃ R, ρ = ι * ShelfEquiv.toPermHom R φ ∧
        ((∀ x y : R, ρ x ◃ y = x ◃⁻¹ y) ∨ (∀ x y : R, ρ (x ◃ y) = x ◃ ρ y)) := by
  rw [good_iff_sq_eq_one_and_mem_anti_and_act]
  refine ⟨fun ⟨hsq, hanti, hact⟩ ↦ ⟨hsq, (autEquivAnti hι).symm ⟨ρ, hanti⟩, ?_, hact⟩,
    fun ⟨hsq, φ, hφ, hact⟩ ↦ ⟨hsq, hφ ▸ mul_aut_mem_anti hι φ, hact⟩⟩
  rw [← autEquivAnti_apply hι]
  exact (congrArg Subtype.val ((autEquivAnti hι).apply_symm_apply ⟨ρ, hanti⟩)).symm

/-- For a finite rack `R`, `Nat.card (Good R) ≤ Nat.card (Anti R)`. -/
theorem card_good_le_card_anti [Finite R] : Nat.card (Good R) ≤ Nat.card (Anti R) :=
  Nat.card_le_card_of_injective (Set.inclusion good_subset_anti) (Set.inclusion_injective _)

/-- For a self-dual rack `R`, `Nat.card (Anti R) = Nat.card (R ≃◃ R)`. -/
theorem card_anti_eq_card_aut (h : IsSelfDual R) :
    Nat.card (Anti R) = Nat.card (R ≃◃ R) :=
  let ⟨_, hι⟩ := h; Nat.card_congr (autEquivAnti hι).symm

/-- For any finite rack `R`, `Nat.card (Good R) ≤ Nat.card (R ≃◃ R)`. -/
theorem card_good_le_card_aut [Finite R] : Nat.card (Good R) ≤ Nat.card (R ≃◃ R) := by
  by_cases h : IsSelfDual R
  · exact card_good_le_card_anti.trans (card_anti_eq_card_aut h).le
  · simp [good_eq_empty_of_not_isSelfDual h]

/-- For a finite self-dual rack, `Nat.card (Good R) = Nat.card (R ≃◃ R)` iff every
antiautomorphism is an involution commuting with all left actions. -/
theorem card_good_eq_card_aut_iff [Finite R] (h : IsSelfDual R) :
    Nat.card (Good R) = Nat.card (R ≃◃ R) ↔
      ∀ ρ ∈ Anti R, ρ ^ 2 = 1 ∧ ∀ x y : R, ρ (x ◃ y) = x ◃ ρ y := by
  rw [← card_anti_eq_card_aut h]
  refine ⟨fun hcard ρ hρ ↦ ?_, fun h_all ↦ ?_⟩
  · classical
    let : Fintype (Good R) := Fintype.ofFinite (Good R)
    let : Fintype (Anti R) := Fintype.ofFinite (Anti R)
    have hbij : Function.Bijective (Set.inclusion (good_subset_anti (R := R))) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Set.inclusion_injective _, by simpa only [Nat.card_eq_fintype_card] using hcard⟩
    obtain ⟨⟨σ, hσ⟩, hσeq⟩ := hbij.surjective ⟨ρ, hρ⟩
    have hEq : σ = ρ := congrArg Subtype.val hσeq
    exact hEq ▸ ⟨(perm_involutive_iff_sq_eq_one σ).mp hσ.1, fun x y ↦ hσ.symm_act y x⟩
  · have hsub : Anti R ⊆ Good R := fun ρ hρ ↦
      (good_iff_sq_eq_one_and_mem_anti_and_act ρ).mpr
        ⟨(h_all ρ hρ).1, hρ, .inr (h_all ρ hρ).2⟩
    rw [Set.Subset.antisymm good_subset_anti hsub]

/-- A faithful rack admits at most one good involution. -/
theorem subsingleton_good_of_isFaithful (h : IsFaithful R) : (Good R).Subsingleton :=
  fun _ h₁ _ h₂ ↦ Equiv.ext fun x ↦ isFaithful_iff.mp h _ _ fun y ↦ by
    rw [h₁.symm_act_eq_invAct y x, h₂.symm_act_eq_invAct y x]

/-- A rack is involutory iff the identity permutation `1` is a good involution. -/
theorem isInvolutory_iff_one_mem_good : IsInvolutory R ↔ (1 : Equiv.Perm R) ∈ Good R := by
  rw [isInvolutory_iff_invAct_eq_act, mem_good_iff, isGoodInvolution_iff]
  exact ⟨fun h ↦ ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun x y ↦ (h y x).symm⟩,
    fun h x y ↦ (h.2.2 y x).symm⟩

/-- A faithful involutory rack has `Good R = {1}`. -/
theorem good_eq_singleton_one_of_isFaithful_of_isInvolutory
    (hf : IsFaithful R) (hi : IsInvolutory R) : Good R = {1} :=
  (subsingleton_good_of_isFaithful hf).eq_singleton_of_mem (isInvolutory_iff_one_mem_good.mp hi)

private theorem isInvolutory_of_good_mem_aut {ρ : Equiv.Perm R} (hρ : ρ ∈ Good R)
    {φ : R ≃◃ R} (hφ : ShelfEquiv.toPermHom R φ = ρ) : IsInvolutory R := by
  rw [isInvolutory_iff_invAct_eq_act]; intro x y
  have h1 := Equiv.congr_fun hφ (x ◃ ρ.symm y)
  have h2 := Equiv.congr_fun hφ x
  have h3 := Equiv.congr_fun hφ (ρ.symm y)
  simp only [ShelfEquiv.toPermHom_apply] at h1 h2 h3
  have hact : ρ (x ◃ ρ.symm y) = ρ x ◃ ρ (ρ.symm y) := by rw [← h1, ← h2, ← h3, φ.map_act]
  calc x ◃⁻¹ y = ρ x ◃ y := (hρ.symm_act_eq_invAct y x).symm
    _ = ρ x ◃ ρ (ρ.symm y) := by rw [ρ.apply_symm_apply]
    _ = ρ (x ◃ ρ.symm y) := hact.symm
    _ = x ◃ ρ (ρ.symm y) := hρ.symm_act (ρ.symm y) x
    _ = x ◃ y := by rw [ρ.apply_symm_apply]

/-- **Kamada--Oshiro (1)**: a rack is involutory iff `Good R` is nonempty and contained in
`Set.range (ShelfEquiv.toPermHom R)`. -/
theorem isInvolutory_iff_good_nonempty_subset_aut :
    IsInvolutory R ↔ (Good R).Nonempty ∧ Good R ⊆ Set.range (ShelfEquiv.toPermHom R) :=
  ⟨fun h ↦ ⟨⟨1, isInvolutory_iff_one_mem_good.mp h⟩,
      fun _ hρ ↦ anti_eq_range_toPermHom_of_isInvolutory h ▸ good_subset_anti hρ⟩,
    fun ⟨⟨_, hρ⟩, hsub⟩ ↦ let ⟨_, hφ⟩ := hsub hρ; isInvolutory_of_good_mem_aut hρ hφ⟩

/-- **Kamada--Oshiro (2)**: a rack is involutory iff some good involution is a rack
automorphism. -/
theorem isInvolutory_iff_exists_good_mem_aut :
    IsInvolutory R ↔ ∃ ρ ∈ Good R, ρ ∈ Set.range (ShelfEquiv.toPermHom R) :=
  ⟨fun h ↦ ⟨1, isInvolutory_iff_one_mem_good.mp h, 1, map_one _⟩,
    fun ⟨_, hρ, _, hφ⟩ ↦ isInvolutory_of_good_mem_aut hρ hφ⟩

/-- In an involutory rack, `φ : R ≃◃ R` gives a good involution iff `φ ^ 2 = 1` and `φ`
centralizes `Rack.innerAutSubgroup R`. -/
theorem toPermHom_mem_good_iff_of_isInvolutory (h : IsInvolutory R) (φ : R ≃◃ R) :
    ShelfEquiv.toPermHom R φ ∈ Good R ↔
      φ ^ 2 = 1 ∧ φ ∈ Subgroup.centralizer (innerAutSubgroup R : Set (R ≃◃ R)) := by
  rw [mem_good_iff, isGoodInvolution_iff_sq_eq_one, mem_centralizer_innerAutSubgroup_iff]
  have hsq : (ShelfEquiv.toPermHom R φ) ^ 2 = 1 ↔ φ ^ 2 = 1 := by
    rw [← map_pow, ← map_one (ShelfEquiv.toPermHom R)]
    exact (ShelfEquiv.toPermHom_injective R).eq_iff
  refine ⟨fun ⟨hs, hright, _⟩ ↦ ⟨hsq.mp hs, hright⟩, fun ⟨hs, hright⟩ ↦ ⟨hsq.mpr hs, hright, ?_⟩⟩
  intro x y
  calc φ x ◃ y = φ x ◃ φ (φ⁻¹ y) := by rw [φ.apply_inv_self]
    _ = φ (x ◃ φ⁻¹ y) := (φ.map_act x (φ⁻¹ y)).symm
    _ = x ◃ φ (φ⁻¹ y) := hright x (φ⁻¹ y)
    _ = x ◃ y := by rw [φ.apply_inv_self]
    _ = x ◃⁻¹ y := (isInvolutory_iff_invAct_eq_act.mp h x y).symm

/-- In an involutory rack, `Good R` is the image of involutions in the centralizer of
`Rack.innerAutSubgroup R`. -/
theorem good_eq_aut_centralizer_of_isInvolutory (h : IsInvolutory R) :
    Good R = ShelfEquiv.toPermHom R ''
      {φ : R ≃◃ R | φ ^ 2 = 1 ∧ φ ∈ Subgroup.centralizer (innerAutSubgroup R : Set (R ≃◃ R))} := by
  ext ρ
  refine ⟨fun hρ ↦ ?_, fun ⟨φ, hφ, hEq⟩ ↦ hEq ▸ (toPermHom_mem_good_iff_of_isInvolutory h φ).mpr hφ⟩
  obtain ⟨φ, rfl⟩ := (isInvolutory_iff_good_nonempty_subset_aut.mp h).2 hρ
  exact ⟨φ, (toPermHom_mem_good_iff_of_isInvolutory h φ).mp hρ, rfl⟩

/-- If `R` is involutory and `R ≃◃ R` is simple, either `Good R = {1}` or `Good R` consists of
all involutions in `R ≃◃ R`. -/
theorem good_eq_singleton_one_or_involutions_of_isSimple_aut
    (h : IsInvolutory R) [IsSimpleGroup (R ≃◃ R)] :
    Good R = {1} ∨ Good R = {ρ ∈ Set.range (ShelfEquiv.toPermHom R) | ρ ^ 2 = 1} := by
  let C : Subgroup (R ≃◃ R) := Subgroup.centralizer (innerAutSubgroup R : Set (R ≃◃ R))
  have : C.Normal := Subgroup.normal_centralizer
  rcases Subgroup.Normal.eq_bot_or_eq_top C with hC | hC
  · left; rw [good_eq_aut_centralizer_of_isInvolutory h]; ext ρ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h1 ↦ ⟨1, ⟨one_pow 2, Subgroup.one_mem _⟩, by simp [h1]⟩⟩
    rintro ⟨φ, ⟨_, hφC⟩, rfl⟩; change φ ∈ C at hφC
    rw [hC, Subgroup.mem_bot] at hφC; simp [hφC]
  · right; rw [good_eq_aut_centralizer_of_isInvolutory h]; ext ρ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨φ, ⟨hsq, _⟩, hEq⟩ ↦ ⟨⟨φ, hEq⟩, by rw [← hEq, ← map_pow, hsq, map_one]⟩, ?_⟩
    rintro ⟨⟨φ, rfl⟩, hsq⟩
    have hφsq : φ ^ 2 = 1 :=
      ShelfEquiv.toPermHom_injective R (by simpa [map_pow, map_one] using hsq)
    exact ⟨φ, ⟨hφsq, by change φ ∈ C; rw [hC]; exact Subgroup.mem_top φ⟩, rfl⟩

end Good
end Rack

namespace Quandle

/-- A quandle `Q` is trivial iff every involution of `Q` is a good involution. -/
theorem good_eq_involutions_iff_isTrivial {Q : Type*} [Quandle Q] :
    Rack.Good Q = {ρ : Equiv.Perm Q | Function.Involutive ρ} ↔ Shelf.IsTrivial Q := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · classical
    let σ : Equiv.Perm Q := Equiv.swap x y
    have hσinv : Function.Involutive σ := fun z ↦ by
      simpa only [Equiv.trans_apply, Equiv.refl_apply] using Equiv.congr_fun (Equiv.swap_swap x y) z
    have hσ : σ ∈ Rack.Good Q := by rw [h]; exact hσinv
    have hact := hσ.symm_act y x; simp only [σ, Equiv.swap_apply_right, Quandle.fix] at hact
    simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap x y) hact
  · ext ρ
    simp only [Rack.mem_good_iff, Rack.isGoodInvolution_iff, Set.mem_ofPred_eq]
    refine ⟨fun hρ ↦ hρ.1, fun hinv ↦ ⟨hinv, fun x y ↦ by rw [h y x, h y (ρ x)],
      fun x y ↦ by rw [h (ρ y) x, (Rack.isTrivial_iff_invAct.mp h) y x]⟩⟩

/-! ### Conjugation, Core, and Generalized Alexander Quandles -/

/-- Group inversion `Equiv.inv G` is a good involution of `Quandle.Conj G`. -/
theorem inv_mem_good_conj (G : Type*) [Group G] :
    (Equiv.inv G : Equiv.Perm (Conj G)) ∈ Rack.Good (Conj G) :=
  ⟨inv_inv, fun x y ↦ by simp only [Equiv.inv_apply, conj_act_eq_conj]; group,
   fun x y ↦ by simp only [Equiv.inv_apply, conj_act_eq_conj, conj_invAct_eq]; group⟩

/-- Inversion on an inversion-closed subquandle of `Conj G` is a good involution. -/
theorem subquandleInvPerm_mem_good {G : Type*} [Group G]
    (U : Subquandle (Conj G)) (hinv : ∀ x ∈ U, ((x : G)⁻¹ : Conj G) ∈ U) :
    subquandleInvPerm U hinv ∈ Rack.Good U :=
  ⟨subquandleInvPerm_involutive U hinv,
   fun x y ↦ Subtype.ext <| by
     rw [subquandleInvPerm_apply, Subrack.coe_act, Subrack.coe_act, subquandleInvPerm_apply,
       conj_act_eq_conj, conj_act_eq_conj]; group,
   fun x y ↦ Subtype.ext <| by
     rw [Subrack.coe_act, Subrack.coe_invAct, subquandleInvPerm_apply, conj_act_eq_conj,
       conj_invAct_eq]; group⟩

namespace Core
/-- Left translation by `z : G` lifted as a permutation of `Quandle.Core G`. -/
def mulLeftPerm {G : Type*} [Group G] (z : G) : Equiv.Perm (Core G) :=
  (Core.equiv G).symm.permCongr (Equiv.mulLeft z)

/-- Evaluation of `Quandle.Core.mulLeftPerm`. -/
@[simp, grind =] theorem mulLeftPerm_apply {G : Type*} [Group G] (z : G) (x : Core G) :
    mulLeftPerm z x = ofVal (z * x.val) := by rfl

/-- Right translation by `z : G` lifted as a permutation of `Quandle.Core G`. -/
def mulRightPerm {G : Type*} [Group G] (z : G) : Equiv.Perm (Core G) :=
  (Core.equiv G).symm.permCongr (Equiv.mulRight z)

/-- Evaluation of `Quandle.Core.mulRightPerm`. -/
@[simp, grind =] theorem mulRightPerm_apply {G : Type*} [Group G] (z : G) (x : Core G) :
    mulRightPerm z x = ofVal (x.val * z) := by rfl
end Core

/-- Left translation `Core.mulLeftPerm z` is good iff `z ∈ Z(G)` and `z ^ 2 = 1`. -/
theorem mulLeft_mem_good_core_iff {G : Type*} [Group G] (z : G) :
    Core.mulLeftPerm z ∈ Rack.Good (Core G) ↔ z ∈ Subgroup.center G ∧ z ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hz, hz2⟩ ↦ ?_⟩
  · have h11 := congrArg Core.val (h.symm_act_eq_invAct (Core.ofVal 1) (Core.ofVal 1))
    simp only [Core.mulLeftPerm_apply, Core.act_eq, Core.invAct_eq, Core.val_ofVal,
      mul_one, inv_one] at h11
    have hz2 : z ^ 2 = 1 := by simpa [sq] using h11
    refine ⟨Subgroup.mem_center_iff.mpr fun g ↦ ?_, hz2⟩
    have h1g := congrArg Core.val (h.symm_act_eq_invAct (Core.ofVal g⁻¹) (Core.ofVal 1))
    simp only [Core.mulLeftPerm_apply, Core.act_eq, Core.invAct_eq, Core.val_ofVal,
      mul_one, inv_inv, one_mul] at h1g
    calc g * z = z * g * z * z := by rw [h1g]
      _ = z * g * (z * z) := by rw [mul_assoc (z * g) z z]
      _ = z * g := by rw [← sq, hz2, mul_one]
  · have hzcomm : ∀ g : G, g * z = z * g := Subgroup.mem_center_iff.mp hz
    have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz2)
    refine ⟨fun x ↦ Core.ext <| by change z * (z * x.val) = x.val; rw [← mul_assoc, ← sq, hz2,
        one_mul],
      fun x y ↦ Core.ext <| by
        simp only [Core.mulLeftPerm_apply, Core.act_eq, Core.val_ofVal, mul_inv_rev, hzinv]
        calc z * (y.val * x.val⁻¹ * y.val) = (z * y.val) * (x.val⁻¹ * y.val) := by
              simp only [mul_assoc]
          _ = (y.val * z) * (x.val⁻¹ * y.val) := by rw [← hzcomm y.val]
          _ = y.val * ((z * x.val⁻¹) * y.val) := by simp only [mul_assoc]
          _ = y.val * (x.val⁻¹ * z) * y.val := by rw [← hzcomm x.val⁻¹, ← mul_assoc],
      fun x y ↦ Core.ext <| by
        simp only [Core.mulLeftPerm_apply, Core.act_eq, Core.invAct_eq, Core.val_ofVal]
        calc z * y.val * x.val⁻¹ * (z * y.val) = z * (y.val * x.val⁻¹ * z) * y.val := by
              simp only [mul_assoc]
          _ = z * (z * (y.val * x.val⁻¹)) * y.val := by rw [hzcomm (y.val * x.val⁻¹)]
          _ = z * z * (y.val * x.val⁻¹) * y.val := by simp only [mul_assoc]
          _ = y.val * x.val⁻¹ * y.val := by rw [← sq, hz2, one_mul]⟩

/-- Every central element `z` with `z ^ 2 = 1` induces a good involution `Core.mulLeftPerm z`. -/
theorem mul_mem_good_core {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (hz2 : z ^ 2 = 1) : Core.mulLeftPerm z ∈ Rack.Good (Core G) :=
  (mulLeft_mem_good_core_iff z).mpr ⟨hz, hz2⟩

/-- Every central element `z` with `z ^ 2 = 1` induces a good involution `Core.mulRightPerm z`. -/
theorem mulRight_mem_good_core {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (hz2 : z ^ 2 = 1) : Core.mulRightPerm z ∈ Rack.Good (Core G) := by
  have heq : Core.mulRightPerm z = Core.mulLeftPerm z := Equiv.ext fun x ↦ by
    simp only [Core.mulRightPerm_apply, Core.mulLeftPerm_apply]
    exact congrArg Core.ofVal (Subgroup.mem_center_iff.mp hz x.val)
  exact heq ▸ mul_mem_good_core hz hz2

/-- `Quandle.GenAlexander G φ` is involutory iff `φ ^ 2 = 1`. -/
theorem isInvolutory_genAlexander_iff_sq_eq_one (G : Type*) [Group G] (φ : MulAut G) :
    Rack.IsInvolutory (GenAlexander G φ) ↔ φ ^ 2 = 1 := by
  rw [Rack.isInvolutory_iff_invAct_eq_act]
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext g
    have h1 := congrArg GenAlexander.val (h (GenAlexander.ofVal 1) (GenAlexander.ofVal g))
    simp only [GenAlexander.invAct_eq, GenAlexander.act_eq, GenAlexander.val_ofVal,
      inv_one, mul_one] at h1
    change (φ * φ) g = g; rw [MulAut.mul_apply, ← h1, φ.apply_symm_apply]
  · have hφ : ∀ g : G, φ.symm g = φ g := fun g ↦
      φ.injective (by simpa [sq] using (DFunLike.congr_fun h g).symm)
    ext; simp only [GenAlexander.invAct_eq, GenAlexander.act_eq, hφ]

/-- `Quandle.GenAlexander G φ` is involutory iff `φ * φ = 1`. -/
theorem isInvolutory_genAlexander_iff_mul_self (G : Type*) [Group G] (φ : MulAut G) :
    Rack.IsInvolutory (GenAlexander G φ) ↔ φ * φ = 1 := by
  simpa [sq] using isInvolutory_genAlexander_iff_sq_eq_one G φ

/-- **Taniguchi's Theorem**: `Quandle.GenAlexander G φ` admits a good involution iff it is
involutory. -/
theorem genAlexander_good_nonempty_iff_isInvolutory (G : Type*) [Group G] (φ : MulAut G) :
    (Rack.Good (GenAlexander G φ)).Nonempty ↔ Rack.IsInvolutory (GenAlexander G φ) := by
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun h ↦ ⟨1, Rack.isInvolutory_iff_one_mem_good.mp h⟩⟩
  rw [isInvolutory_genAlexander_iff_sq_eq_one]
  set u : G := (ρ (GenAlexander.ofVal 1)).val
  have h11 := congrArg GenAlexander.val
    (hρ.symm_act_eq_invAct (GenAlexander.ofVal 1) (GenAlexander.ofVal 1))
  simp only [GenAlexander.act_eq, GenAlexander.invAct_eq, GenAlexander.val_ofVal,
    one_mul, inv_one, mul_one, map_one] at h11
  ext g
  have h1g := congrArg GenAlexander.val
    (hρ.symm_act_eq_invAct (GenAlexander.ofVal g) (GenAlexander.ofVal 1))
  simp only [GenAlexander.act_eq, GenAlexander.invAct_eq, GenAlexander.val_ofVal,
    inv_one, mul_one, map_mul, mul_assoc, h11] at h1g
  change (φ * φ) g = g; rw [MulAut.mul_apply, h1g, φ.apply_symm_apply]

/-- When `φ ^ 2 ≠ 1`, `Quandle.GenAlexander G φ` has no good involutions. -/
theorem genAlexander_good_eq_empty_of_sq_ne_one {G : Type*} [Group G] {φ : MulAut G}
    (h : φ ^ 2 ≠ 1) : Rack.Good (GenAlexander G φ) = ∅ :=
  Set.eq_empty_of_forall_notMem fun ρ hρ ↦ h ((isInvolutory_genAlexander_iff_sq_eq_one G φ).mp
    ((genAlexander_good_nonempty_iff_isInvolutory G φ).mp ⟨ρ, hρ⟩))

/-- A faithful involutory generalized Alexander quandle has unique good involution `1`. -/
theorem genAlexander_good_eq_singleton_one_of_isFaithful {G : Type*} [Group G] {φ : MulAut G}
    (hf : Rack.IsFaithful (GenAlexander G φ)) (hφ : φ ^ 2 = 1) :
    Rack.Good (GenAlexander G φ) = {1} :=
  Rack.good_eq_singleton_one_of_isFaithful_of_isInvolutory hf
    ((isInvolutory_genAlexander_iff_sq_eq_one G φ).mpr hφ)

end Quandle

/-! ### Symmetric Rack Category (`SymmetricRack`, `SymmetricRackHom`, `SymmetricRackEquiv`) -/

/-- A symmetric rack: a rack equipped with a distinguished good involution. -/
structure SymmetricRack : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Rack structure on the carrier. -/
  [rack : Rack carrier]
  /-- Distinguished good involution on the carrier. -/
  goodInv : Equiv.Perm carrier
  /-- Proof that `goodInv` is a good involution. -/
  isGood : Rack.IsGoodInvolution (R := carrier) goodInv

namespace SymmetricRack
/-- Coercion from a `SymmetricRack` to its underlying carrier type. -/
instance instCoeSort : CoeSort SymmetricRack.{u} (Type u) := ⟨SymmetricRack.carrier⟩
attribute [coe] SymmetricRack.carrier
attribute [instance] SymmetricRack.rack
/-- Packages a rack `R` and `ρ ∈ Rack.Good R` as a `SymmetricRack`. -/
abbrev of {R : Type u} [Rack R] (ρ : Equiv.Perm R) (hρ : ρ ∈ Rack.Good R) :
    SymmetricRack.{u} where
  carrier := R; goodInv := ρ; isGood := Rack.mem_good_iff.mp hρ

/-- Evaluation of `(SymmetricRack.of ρ hρ).goodInv`. -/
@[simp] theorem of_goodInv {R : Type u} [Rack R] (ρ : Equiv.Perm R) (hρ : ρ ∈ Rack.Good R) :
    (of ρ hρ).goodInv = ρ := by rfl

/-- Good involution axiom `R.goodInv (R.goodInv x) = x`. -/
@[simp, grind =] theorem goodInv_goodInv (R : SymmetricRack.{u}) (x : R) :
    R.goodInv (R.goodInv x) = x := R.isGood.involution x

/-- Good involution axiom `R.goodInv (x ◃ y) = x ◃ R.goodInv y`. -/
@[simp, grind =] theorem goodInv_act (R : SymmetricRack.{u}) (x y : R) :
    R.goodInv (x ◃ y) = x ◃ R.goodInv y := R.isGood.symm_act y x

/-- Good involution axiom `R.goodInv x ◃ y = x ◃⁻¹ y`. -/
@[simp, grind =] theorem act_goodInv_left (R : SymmetricRack.{u}) (x y : R) :
    R.goodInv x ◃ y = x ◃⁻¹ y := R.isGood.symm_act_eq_invAct y x

/-- Dual (opposite) symmetric rack `(Rᵐᵒᵖ, op ∘ ρ ∘ unop)`. -/
@[expose] def opposite (R : SymmetricRack.{u}) : SymmetricRack.{u} where
  carrier := Rᵐᵒᵖ
  goodInv := MulOpposite.opEquiv.permCongr R.goodInv
  isGood := by
    rw [Rack.isGoodInvolution_iff]
    exact ⟨fun x ↦ by induction x; simp,
      fun x y ↦ by induction x; induction y; simp [Rack.IsGoodInvolution.symm_invAct R.isGood],
      fun x y ↦ by
        induction x; induction y; simp [Rack.IsGoodInvolution.symm_invAct_eq_act R.isGood]⟩

/-- Evaluation of `(SymmetricRack.opposite R).goodInv` on `MulOpposite.op x`. -/
@[simp, grind =] theorem opposite_goodInv_op (R : SymmetricRack.{u}) (x : R) :
    R.opposite.goodInv (MulOpposite.op x) = MulOpposite.op (R.goodInv x) := by rfl

/-- Symmetric rack structure on `Quandle.Conj G` via group inversion. -/
abbrev conj (G : Type u) [Group G] : SymmetricRack.{u} :=
  of (Equiv.inv G : Equiv.Perm (Quandle.Conj G)) (Quandle.inv_mem_good_conj G)
end SymmetricRack

/-- Homomorphism of symmetric racks: a shelf homomorphism preserving the good involutions. -/
structure SymmetricRackHom (R₁ : SymmetricRack.{u}) (R₂ : SymmetricRack.{v}) extends
    R₁ →◃ R₂ where
  /-- Compatibility with the distinguished good involutions. -/
  map_goodInv' : ∀ x : R₁, toFun (R₁.goodInv x) = R₂.goodInv (toFun x)

namespace SymmetricRackHom
section Hom
variable {R₁ : SymmetricRack.{u}} {R₂ : SymmetricRack.{v}} {R₃ : SymmetricRack.{w}}
  {R₄ : SymmetricRack.{u}}
/-- `FunLike` instance for `SymmetricRackHom`. -/
instance instFunLike : FunLike (SymmetricRackHom R₁ R₂) R₁ R₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk f hf =>
      cases g with | mk g hg => congr 1; exact ShelfHom.ext (by dsimp only at h; exact h)

/-- `f.toFun` agrees with function coercion `⇑f`. -/
theorem toFun_eq_coe (f : SymmetricRackHom R₁ R₂) : f.toFun = f := by rfl

/-- Underlying `ShelfHom` agrees pointwise with `f`. -/
@[simp] theorem coe_toShelfHom (f : SymmetricRackHom R₁ R₂) : ⇑f.toShelfHom = f := by rfl

/-- Two symmetric rack homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : SymmetricRackHom R₁ R₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- A symmetric rack homomorphism preserves `◃`. -/
@[simp, grind =] theorem map_act (f : SymmetricRackHom R₁ R₂) (x y : R₁) :
    f (x ◃ y) = f x ◃ f y := f.map_act'

/-- A symmetric rack homomorphism preserves `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : SymmetricRackHom R₁ R₂) (x y : R₁) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y

/-- A symmetric rack homomorphism intertwines the distinguished good involutions. -/
@[simp, grind =] theorem map_goodInv (f : SymmetricRackHom R₁ R₂) (x : R₁) :
    f (R₁.goodInv x) = R₂.goodInv (f x) := f.map_goodInv' x

/-- Identity symmetric rack homomorphism. -/
def id (R : SymmetricRack.{u}) : SymmetricRackHom R R := ⟨ShelfHom.id R, fun _ ↦ rfl⟩

/-- Inhabited instance via `SymmetricRackHom.id`. -/
instance instInhabited (R : SymmetricRack.{u}) : Inhabited (SymmetricRackHom R R) := ⟨id R⟩

/-- Evaluation of `SymmetricRackHom.id`. -/
@[simp, grind =] theorem id_apply (R : SymmetricRack.{u}) (x : R) : id R x = x := by rfl

/-- Composition of symmetric rack homomorphisms. -/
def comp (g : SymmetricRackHom R₂ R₃) (f : SymmetricRackHom R₁ R₂) : SymmetricRackHom R₁ R₃ where
  toShelfHom := g.toShelfHom.comp f.toShelfHom
  map_goodInv' x := by simp

/-- Evaluation of `SymmetricRackHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : SymmetricRackHom R₂ R₃) (f : SymmetricRackHom R₁ R₂)
    (x : R₁) : g.comp f x = g (f x) := by rfl

/-- Right identity for `SymmetricRackHom.comp`. -/
@[simp] theorem comp_id (f : SymmetricRackHom R₁ R₂) : f.comp (id R₁) = f := by ext x; rfl

/-- Left identity for `SymmetricRackHom.comp`. -/
@[simp] theorem id_comp (f : SymmetricRackHom R₁ R₂) : (id R₂).comp f = f := by ext x; rfl

/-- Associativity of `SymmetricRackHom.comp`. -/
theorem comp_assoc (h : SymmetricRackHom R₃ R₄) (g : SymmetricRackHom R₂ R₃)
    (f : SymmetricRackHom R₁ R₂) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl
end Hom
end SymmetricRackHom

/-- Isomorphism of symmetric racks: a rack isomorphism preserving the good involutions. -/
structure SymmetricRackEquiv (R₁ : SymmetricRack.{u}) (R₂ : SymmetricRack.{v}) extends
    R₁ ≃◃ R₂, SymmetricRackHom R₁ R₂

/-- Underlying `SymmetricRackHom` of a `SymmetricRackEquiv`. -/
add_decl_doc SymmetricRackEquiv.toSymmetricRackHom

namespace SymmetricRackEquiv
section Equiv
variable {R₁ : SymmetricRack.{u}} {R₂ : SymmetricRack.{v}} {R₃ : SymmetricRack.{w}}
/-- `EquivLike` instance for `SymmetricRackEquiv`. -/
instance instEquivLike : EquivLike (SymmetricRackEquiv R₁ R₂) R₁ R₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact ShelfEquiv.ext (congrFun h₁)

/-- Coercion to `ShelfEquiv` agrees pointwise. -/
@[simp] theorem coe_toShelfEquiv (e : SymmetricRackEquiv R₁ R₂) : ⇑e.toShelfEquiv = e := by rfl

/-- Coercion to `SymmetricRackHom` agrees pointwise. -/
@[simp] theorem coe_toSymmetricRackHom (e : SymmetricRackEquiv R₁ R₂) :
    ⇑e.toSymmetricRackHom = e := by rfl

/-- Two symmetric rack isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : SymmetricRackEquiv R₁ R₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Preservation of `◃` by a symmetric rack isomorphism. -/
@[simp, grind =] theorem map_act (e : SymmetricRackEquiv R₁ R₂) (x y : R₁) :
    e (x ◃ y) = e x ◃ e y := e.map_act'

/-- Preservation of `◃⁻¹` by a symmetric rack isomorphism. -/
@[simp, grind =] theorem map_invAct (e : SymmetricRackEquiv R₁ R₂) (x y : R₁) :
    e (x ◃⁻¹ y) = e x ◃⁻¹ e y := e.toShelfEquiv.map_invAct x y

/-- Preservation of the good involution by a symmetric rack isomorphism. -/
@[simp, grind =] theorem map_goodInv (e : SymmetricRackEquiv R₁ R₂) (x : R₁) :
    e (R₁.goodInv x) = R₂.goodInv (e x) := e.map_goodInv' x

/-- Bijectivity of a symmetric rack isomorphism. -/
protected theorem bijective (e : SymmetricRackEquiv R₁ R₂) : Function.Bijective e :=
  EquivLike.bijective e

/-- Injectivity of a symmetric rack isomorphism. -/
protected theorem injective (e : SymmetricRackEquiv R₁ R₂) : Function.Injective e :=
  EquivLike.injective e

/-- Surjectivity of a symmetric rack isomorphism. -/
protected theorem surjective (e : SymmetricRackEquiv R₁ R₂) : Function.Surjective e :=
  EquivLike.surjective e

/-- Identity symmetric rack isomorphism. -/
@[refl] def refl (R : SymmetricRack.{u}) : SymmetricRackEquiv R R :=
  ⟨ShelfEquiv.refl R, fun _ ↦ rfl⟩

/-- Inhabited instance via `SymmetricRackEquiv.refl`. -/
instance instInhabited (R : SymmetricRack.{u}) : Inhabited (SymmetricRackEquiv R R) := ⟨refl R⟩

/-- Evaluation of `SymmetricRackEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (R : SymmetricRack.{u}) (x : R) : refl R x = x := by rfl

/-- Inverse symmetric rack isomorphism. -/
@[symm] def symm (e : SymmetricRackEquiv R₁ R₂) : SymmetricRackEquiv R₂ R₁ where
  toShelfEquiv := e.toShelfEquiv.symm
  map_goodInv' y := e.injective <| by
    rw [ShelfEquiv.toFun_eq_coe, ← coe_toShelfEquiv, e.toShelfEquiv.apply_symm_apply,
      coe_toShelfEquiv, e.map_goodInv, ← coe_toShelfEquiv, e.toShelfEquiv.apply_symm_apply]

/-- Evaluation of `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : SymmetricRackEquiv R₁ R₂) (x : R₁) :
    e.symm (e x) = x := e.toShelfEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : SymmetricRackEquiv R₁ R₂) (y : R₂) :
    e (e.symm y) = y := e.toShelfEquiv.apply_symm_apply y

/-- Composition of symmetric rack isomorphisms in diagram order. -/
@[trans] def trans (e₁ : SymmetricRackEquiv R₁ R₂) (e₂ : SymmetricRackEquiv R₂ R₃) :
    SymmetricRackEquiv R₁ R₃ where
  toShelfEquiv := e₁.toShelfEquiv.trans e₂.toShelfEquiv
  map_goodInv' x := by simp

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : SymmetricRackEquiv R₁ R₂) (e₂ : SymmetricRackEquiv R₂ R₃)
    (x : R₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Any bijective symmetric rack homomorphism upgrades to a `SymmetricRackEquiv`. -/
noncomputable def ofBijective (f : SymmetricRackHom R₁ R₂) (hf : Function.Bijective f) :
    SymmetricRackEquiv R₁ R₂ where
  toShelfEquiv := ShelfEquiv.ofBijective f.toShelfHom hf
  map_goodInv' := f.map_goodInv

/-- Evaluation of `SymmetricRackEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : SymmetricRackHom R₁ R₂)
    (hf : Function.Bijective f) (x : R₁) : ofBijective f hf x = f x := by rfl

/-- Automorphism group structure on `SymmetricRackEquiv R R`. -/
instance instGroup (R : SymmetricRack.{u}) : Group (SymmetricRackEquiv R R) where
  mul e₁ e₂ := e₂.trans e₁; one := refl R; inv := symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel e := ext fun x ↦ by change e.symm (e x) = x; exact e.symm_apply_apply x

/-- Evaluation of `1 : SymmetricRackEquiv R R`. -/
@[simp, grind =] theorem one_apply (R : SymmetricRack.{u}) (x : R) :
    (1 : SymmetricRackEquiv R R) x = x := by rfl

/-- Evaluation of `e₁ * e₂` in `SymmetricRackEquiv R R`. -/
@[simp, grind =] theorem mul_apply {R : SymmetricRack.{u}} (e₁ e₂ : SymmetricRackEquiv R R)
    (x : R) : (e₁ * e₂) x = e₁ (e₂ x) := by rfl

/-- Evaluation of `e⁻¹` in `SymmetricRackEquiv R R`. -/
@[simp, grind =] theorem inv_apply {R : SymmetricRack.{u}} (e : SymmetricRackEquiv R R) (x : R) :
    e⁻¹ x = e.symm x := by rfl
end Equiv
end SymmetricRackEquiv

namespace SymmetricRack
/-- Every symmetric rack `R` is canonically isomorphic to `R.opposite` via `R.goodInv`. -/
def equivOpposite (R : SymmetricRack.{u}) : SymmetricRackEquiv R R.opposite where
  toShelfEquiv := Rack.antiEquivOpposite R ⟨R.goodInv, Rack.good_subset_anti R.isGood⟩
  map_goodInv' _ := rfl

/-- Evaluation of `SymmetricRack.equivOpposite R`. -/
@[simp, grind =] theorem equivOpposite_apply (R : SymmetricRack.{u}) (x : R) :
    equivOpposite R x = MulOpposite.op (R.goodInv x) := by rfl
end SymmetricRack

/-! ### Canonical Open Conjecture Predicates -/

namespace Rack
/-- **Connected Non-Involutory Good Involution Conjecture**: every connected non-involutory
quandle admits at most one good involution. -/
def ConnectedNoninvolutoryGoodInvolutionConjecture : Prop :=
  ∀ (Q : Type u) [Quandle Q], IsConnected Q → ¬ IsInvolutory Q → (Good Q).Subsingleton

/-- Definitional unfolding of `Rack.ConnectedNoninvolutoryGoodInvolutionConjecture`. -/
theorem connectedNoninvolutoryGoodInvolutionConjecture_def :
    ConnectedNoninvolutoryGoodInvolutionConjecture.{u} =
      ∀ (Q : Type u) [Quandle Q], IsConnected Q → ¬ IsInvolutory Q → (Good Q).Subsingleton := by
  rfl
end Rack

namespace Quandle
/-- **Conjugacy-Class Good Involution Conjecture**: if a conjugacy class `X` generates
`H = Subgroup.closure X` inside `G` and `z₁ ≠ z₂ ∈ Z(H)` satisfy `zᵢ * X⁻¹ ⊆ X`, then
`x ^ 2 ∈ Z(H)` for all `x ∈ X`. -/
def ConjClassGoodInvolutionConjecture : Prop :=
  ∀ (G : Type u) [Group G] (X : Set G),
    let H := Subgroup.closure X
    (∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X) →
    (∃ x ∈ X, ∀ y ∈ X, ∃ h ∈ H, h * x * h⁻¹ = y) →
    ∀ z₁ ∈ Subgroup.center H, ∀ z₂ ∈ Subgroup.center H, z₁ ≠ z₂ →
      (∀ x ∈ X, (z₁ : G) * x⁻¹ ∈ X) →
      (∀ x ∈ X, (z₂ : G) * x⁻¹ ∈ X) →
      ∀ x (hx : x ∈ X), (⟨x, Subgroup.subset_closure hx⟩ : H) ^ 2 ∈ Subgroup.center H

/-- Definitional unfolding of `Quandle.ConjClassGoodInvolutionConjecture`. -/
theorem conjClassGoodInvolutionConjecture_def :
    ConjClassGoodInvolutionConjecture.{u} =
      ∀ (G : Type u) [Group G] (X : Set G),
        let H := Subgroup.closure X
        (∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X) →
        (∃ x ∈ X, ∀ y ∈ X, ∃ h ∈ H, h * x * h⁻¹ = y) →
        ∀ z₁ ∈ Subgroup.center H, ∀ z₂ ∈ Subgroup.center H, z₁ ≠ z₂ →
          (∀ x ∈ X, (z₁ : G) * x⁻¹ ∈ X) →
          (∀ x ∈ X, (z₂ : G) * x⁻¹ ∈ X) →
          ∀ x (hx : x ∈ X), (⟨x, Subgroup.subset_closure hx⟩ : H) ^ 2 ∈ Subgroup.center H := by
  rfl
end Quandle

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Quandle
/-- Witness of a nontrivial quandle with a non-identity good involution and a non-involutory
generalized Alexander quandle with empty good-involution set. -/
theorem exists_nontrivial_good_and_empty :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q) (ρ : Equiv.Perm Q),
      ρ ∈ Rack.Good Q ∧ ρ ≠ 1) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.Good Q = ∅) := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj c
  have hneq1 : (Equiv.inv (Equiv.Perm (Fin 3)) : Equiv.Perm (Conj (Equiv.Perm (Fin 3)))) ≠ 1 := by
    intro h
    have hc := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) (Equiv.congr_fun h c)
    exact absurd hc (by decide)
  have hsq : φ ^ 2 ≠ 1 := by
    intro h
    have h01 := DFunLike.congr_fun h (Equiv.swap (0 : Fin 3) 1)
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h01
    exact absurd h0 (by decide)
  exact ⟨⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance,
      (Equiv.inv (Equiv.Perm (Fin 3)) : Equiv.Perm (Conj (Equiv.Perm (Fin 3)))),
      inv_mem_good_conj _, hneq1⟩,
    ⟨GenAlexander (Equiv.Perm (Fin 3)) φ, inferInstance, inferInstance,
      genAlexander_good_eq_empty_of_sq_ne_one hsq⟩⟩
end Quandle

namespace Rack
/-- Sharpness witness for `Quandle.good_eq_involutions_iff_isTrivial`: a non-trivial rack on
`Fin 2` (not a quandle) whose good involutions exhaust all involutions. -/
theorem exists_nonQuandle_good_eq_involutions :
    ∃ (R : Type) (_ : Rack R),
      ¬ Shelf.IsTrivial R ∧ Good R = {ρ : Equiv.Perm R | Function.Involutive ρ} := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs2 : ∀ x : Fin 2, s (s x) = x := fun x ↦ by
    simpa only [Equiv.trans_apply, Equiv.refl_apply] using Equiv.congr_fun (Equiv.swap_swap 0 1) x
  let r : Rack (Fin 2) :=
    { act := fun _ y ↦ s y
      self_distrib := fun {_ _ z} ↦ rfl
      invAct := fun _ y ↦ s y
      left_inv := fun _ y ↦ hs2 y
      right_inv := fun _ y ↦ hs2 y }
  refine ⟨Fin 2, r, fun h ↦ by
    have h0 := h 0 0; change s 0 = 0 at h0; exact absurd h0 (by decide), ?_⟩
  ext ρ
  refine ⟨fun hρ ↦ hρ.1, fun hinv ↦ ⟨hinv, fun y _ ↦ ?_, fun _ _ ↦ rfl⟩⟩
  change ρ (s y) = s (ρ y)
  have hf : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by omega
  have h01 : ρ 1 ≠ ρ 0 := ρ.injective.ne (by decide)
  rcases hf (ρ 0) with h0 | h0 <;> rcases hf (ρ 1) with h1 | h1 <;> rcases hf y with rfl | rfl <;>
    simp_all [s]
end Rack

end
