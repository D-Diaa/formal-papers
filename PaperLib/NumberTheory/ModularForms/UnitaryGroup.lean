module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.StarRingHom
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Similitude Unitary Groups, Doubling Embeddings, and Skew-Hermitian Jacobi Groups

Layer 3 infrastructure for similitude unitary and unitary groups over commutative `StarRing`s,
split-prime isomorphisms, Garrett doubling embeddings, Klingen/Siegel parabolics, and skew-Hermitian
Heisenberg and Jacobi groups under $g J g^{\mathrm{H}} = \mu J$.

## Main declarations

* `UnitarySimilitude.IsUnitarySimilitude`, `UnitarySimilitude.GU`, `UnitarySimilitude.similitude`,
  `UnitarySimilitude.U`, `UnitarySimilitude.U_one_eq_unitarySubgroup`, `UnitarySimilitude.GU.map`,
  `UnitarySimilitude.U.map`: similitude unitary/unitary groups, similitude character, base change.
* `UnitarySimilitude.SwapProd`, `UnitarySimilitude.guSwapProdMulEquiv`,
  `UnitarySimilitude.uSwapProdMulEquiv`: split-prime `StarRing` and group isomorphisms.
* `UnitarySimilitude.J₂₂`, `UnitarySimilitude.J₃₃`, `UnitarySimilitude.ζ₃₁`,
  `UnitarySimilitude.doublingEmbed`, `UnitarySimilitude.doublingEmbed22`,
  `UnitarySimilitude.embed22To33`, `UnitarySimilitude.klingenParabolic`,
  `UnitarySimilitude.siegelParabolic`: skew-Hermitian forms, doubling embeddings, and parabolics.
* `UnitarySimilitude.SkewHeisenberg`, `UnitarySimilitude.SkewJacobi`,
  `UnitarySimilitude.heisenbergToU31`, `UnitarySimilitude.jacobiToU31`,
  `UnitarySimilitude.heisenbergToU33`, `UnitarySimilitude.jacobiToU33`,
  `UnitarySimilitude.doublingEmbed_jacobi`: Heisenberg/Jacobi groups and doubling compatibility.
-/
public section
open Matrix
namespace UnitarySimilitude
/-! ### General Similitude Unitary Groups `GU J` and Unitary Groups `U J` -/
section SimilitudePred
variable {n : Type*} [Fintype n] {R : Type*} [CommRing R] [StarRing R]
/-- Predicate asserting $g J g^{\mathrm{H}} = \mu J$ for $J, g \in M_n(R)$ and $\mu \in R$. -/
def IsUnitarySimilitude (J g : Matrix n n R) (μ : R) : Prop := g * J * gᴴ = μ • J
theorem isUnitarySimilitude_def (J g : Matrix n n R) (μ : R) :
    IsUnitarySimilitude J g μ ↔ g * J * gᴴ = μ • J := Iff.rfl
@[simp, grind =] theorem isUnitarySimilitude_iff {J g : Matrix n n R} {μ : R} :
    IsUnitarySimilitude J g μ ↔ g * J * gᴴ = μ • J := Iff.rfl
/-- Product closure for `IsUnitarySimilitude`. -/
theorem IsUnitarySimilitude.mul {J g₁ g₂ : Matrix n n R} {μ₁ μ₂ : R}
    (h₁ : IsUnitarySimilitude J g₁ μ₁) (h₂ : IsUnitarySimilitude J g₂ μ₂) :
    IsUnitarySimilitude J (g₁ * g₂) (μ₁ * μ₂) := by
  rw [isUnitarySimilitude_iff] at h₁ h₂ ⊢
  calc (g₁ * g₂) * J * (g₁ * g₂)ᴴ = g₁ * (g₂ * J * g₂ᴴ) * g₁ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (μ₁ * μ₂) • J := by rw [h₂, Matrix.mul_smul, Matrix.smul_mul, h₁, smul_smul, mul_comm]
theorem isUnitarySimilitude_neg_iff {J g : Matrix n n R} {μ : R} :
    IsUnitarySimilitude (-J) g μ ↔ IsUnitarySimilitude J g μ := by
  simp only [isUnitarySimilitude_iff, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj]
end SimilitudePred
section HasFaithfulSMulForm
variable {n : Type*} {R : Type*} [CommRing R]
/-- Typeclass asserting injectivity of scalar multiplication $r \mapsto r \cdot J$ on $J$. -/
class HasFaithfulSMulForm (J : Matrix n n R) : Prop where
  /-- Injectivity of scalar multiplication on $J$. -/
  eq_of_smul_eq : ∀ {a b : R}, a • J = b • J → a = b
/-- If $J$ has a unit entry, scalar multiplication on $J$ is faithful. -/
theorem HasFaithfulSMulForm.of_exists_isUnit_entry {J : Matrix n n R}
    (hJ : ∃ i j : n, IsUnit (J i j)) : HasFaithfulSMulForm J := ⟨fun {a b} h ↦ by
  rcases hJ with ⟨i, j, u, hu⟩
  have hij : a * (u : R) = b * (u : R) := by
    rw [hu]; simpa [smul_apply] using congrFun (congrFun h i) j
  simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Rˣ) : R)) hij⟩
/-- Any invertible matrix over a nonempty index type has faithful scalar multiplication. -/
theorem HasFaithfulSMulForm.of_isUnit [Fintype n] [DecidableEq n] [Nonempty n] {J : Matrix n n R}
    (hJ : IsUnit J) : HasFaithfulSMulForm J := ⟨fun {a b} h ↦ by
  rcases hJ with ⟨U, rfl⟩
  have h1 : a • (1 : Matrix n n R) = b • (1 : Matrix n n R) := by
    simpa [Matrix.smul_mul] using congrArg (· * (U⁻¹ : (Matrix n n R)ˣ).val) h
  inhabit n; simpa using congrFun (congrFun h1 default) default⟩
/-- The identity matrix over a nonempty index type has faithful scalar multiplication. -/
instance instHasFaithfulSMulFormOne [DecidableEq n] [Nonempty n] :
    HasFaithfulSMulForm (1 : Matrix n n R) := by
  inhabit n; exact HasFaithfulSMulForm.of_exists_isUnit_entry ⟨default, default, by simp⟩
/-- Negating a form preserves `HasFaithfulSMulForm`. -/
instance instHasFaithfulSMulFormNeg {J : Matrix n n R} [HasFaithfulSMulForm J] :
    HasFaithfulSMulForm (-J) :=
  ⟨fun h ↦ HasFaithfulSMulForm.eq_of_smul_eq (J := J) (by simpa [smul_neg] using h)⟩
@[simp] theorem smul_form_eq_iff (J : Matrix n n R) [HasFaithfulSMulForm J] {a b : R} :
    a • J = b • J ↔ a = b := ⟨HasFaithfulSMulForm.eq_of_smul_eq, by rintro rfl; rfl⟩
end HasFaithfulSMulForm
section GeneralGU
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [StarRing R]
private lemma isUnitarySimilitude_unit_inv {J : Matrix n n R} {g : GL n R} {μ : Rˣ}
    (hg : IsUnitarySimilitude J (g : Matrix n n R) (μ : R)) :
    IsUnitarySimilitude J ((g⁻¹ : GL n R) : Matrix n n R) ((μ⁻¹ : Rˣ) : R) := by
  rw [isUnitarySimilitude_iff] at hg ⊢
  have hggH : g.valᴴ * (g⁻¹ : GL n R).valᴴ = 1 := by
    rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  have h1 : J = (μ : R) • ((g⁻¹ : GL n R).val * J * (g⁻¹ : GL n R).valᴴ) := by
    calc J = ((g⁻¹ : GL n R).val * g.val) * J * (g.valᴴ * (g⁻¹ : GL n R).valᴴ) := by
            rw [Units.inv_mul, hggH, Matrix.one_mul, Matrix.mul_one]
      _ = (g⁻¹ : GL n R).val * (g.val * J * g.valᴴ) * (g⁻¹ : GL n R).valᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_smul, Matrix.smul_mul]
  simpa [smul_smul, ← Units.val_mul] using (congrArg (((μ⁻¹ : Rˣ) : R) • ·) h1).symm
/-- The similitude unitary group $\mathrm{GU}(J) \le \mathrm{GL}_n(R)$ for $J \in M_n(R)$. -/
def GU (J : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g | ∃ μ : Rˣ, star (μ : R) = (μ : R) ∧ IsUnitarySimilitude J g.val (μ : R)}
  one_mem' := ⟨1, by simp, by simp [IsUnitarySimilitude]⟩
  mul_mem' := by rintro a b ⟨μ, hμs, hμ⟩ ⟨ν, hνs, hν⟩; exact ⟨μ * ν,
    by rw [Units.val_mul, star_mul, hμs, hνs, mul_comm], by simpa [Units.val_mul] using hμ.mul hν⟩
  inv_mem' := by rintro g ⟨μ, hμs, hμ⟩; refine ⟨μ⁻¹, ?_, isUnitarySimilitude_unit_inv hμ⟩; (
    have hst : star ((μ⁻¹ : Rˣ) : R) * (μ : R) = 1 := by
      have h := congrArg star (Units.mul_inv μ); rwa [star_mul, star_one, hμs] at h
    simpa [mul_assoc] using congrArg (· * ((μ⁻¹ : Rˣ) : R)) hst)
theorem GU_def (J : Matrix n n R) : (GU J : Set (GL n R)) =
    {g | ∃ μ : Rˣ, star (μ : R) = (μ : R) ∧ IsUnitarySimilitude J g.val (μ : R)} := (rfl)
@[simp, grind =] theorem mem_GU_iff {J : Matrix n n R} {g : GL n R} : g ∈ GU J ↔ ∃ μ : Rˣ,
    star (μ : R) = (μ : R) ∧ (g : Matrix n n R) * J * (g : Matrix n n R)ᴴ = (μ : R) • J := Iff.rfl
@[simp] theorem GU_neg (J : Matrix n n R) : GU (-J) = GU J := by ext g; simp [mem_GU_iff]
/-- Under `HasFaithfulSMulForm J`, the similitude multiplier of $g \in \mathrm{GU}(J)$ is unique. -/
theorem existsUnique_similitude {J : Matrix n n R} [HasFaithfulSMulForm J] (g : GU J) :
    ∃! μ : Rˣ, star (μ : R) = (μ : R) ∧ g.1.val * J * g.1.valᴴ = (μ : R) • J :=
  let ⟨μ, hμs, hμ⟩ := g.2; ⟨μ, ⟨hμs, hμ⟩, fun _ ⟨_, hν⟩ ↦
    Units.ext (HasFaithfulSMulForm.eq_of_smul_eq (J := J) (hν.symm.trans hμ))⟩
/-- Similitude character $\nu : \mathrm{GU}(J) \to R^\times$ ($g J g^{\mathrm{H}} = \nu(g) J$). -/
noncomputable def similitude (J : Matrix n n R) [HasFaithfulSMulForm J] : GU J →* Rˣ where
  toFun g := (existsUnique_similitude g).choose
  map_one' := Units.ext <| HasFaithfulSMulForm.eq_of_smul_eq (J := J) <| by
    have h := (existsUnique_similitude (J := J) 1).choose_spec.1.2
    change (1 : Matrix n n R) * J * (1 : Matrix n n R)ᴴ = _ at h; simpa using h.symm
  map_mul' a b := Units.ext <| HasFaithfulSMulForm.eq_of_smul_eq (J := J) <| by
    have ha : IsUnitarySimilitude J a.1.val _ := (existsUnique_similitude a).choose_spec.1.2
    have hb : IsUnitarySimilitude J b.1.val _ := (existsUnique_similitude b).choose_spec.1.2
    simpa [Units.val_mul] using
      (existsUnique_similitude (a * b)).choose_spec.1.2.symm.trans (ha.mul hb)
@[simp] theorem mul_form_mul_conjTranspose {J : Matrix n n R} [HasFaithfulSMulForm J] (g : GU J) :
    (g.1 : Matrix n n R) * J * (g.1 : Matrix n n R)ᴴ = (similitude J g : R) • J :=
  (existsUnique_similitude g).choose_spec.1.2
@[simp] theorem star_similitude {J : Matrix n n R} [HasFaithfulSMulForm J] (g : GU J) :
    star (similitude J g : R) = (similitude J g : R) := (existsUnique_similitude g).choose_spec.1.1
/-- Characterization of `similitude J g = μ` by the defining matrix equation. -/
theorem similitude_eq_iff {J : Matrix n n R} [HasFaithfulSMulForm J] (g : GU J) (μ : Rˣ) :
    similitude J g = μ ↔ (g.1 : Matrix n n R) * J * (g.1 : Matrix n n R)ᴴ = (μ : R) • J :=
  ⟨by rintro rfl; exact mul_form_mul_conjTranspose g, fun h ↦ Units.ext
    (HasFaithfulSMulForm.eq_of_smul_eq (J := J) ((mul_form_mul_conjTranspose g).symm.trans h))⟩
@[simp] theorem similitude_one (J : Matrix n n R) [HasFaithfulSMulForm J] : similitude J 1 = 1 :=
  map_one (similitude J)
@[simp] theorem similitude_mul {J : Matrix n n R} [HasFaithfulSMulForm J] (g h : GU J) :
    similitude J (g * h) = similitude J g * similitude J h := map_mul (similitude J) g h
@[simp] theorem similitude_inv {J : Matrix n n R} [HasFaithfulSMulForm J] (g : GU J) :
    similitude J g⁻¹ = (similitude J g)⁻¹ := map_inv (similitude J) g
/-- Explicit unitary similitude inverse formula for skew-involutive forms ($J^2 = -I_n$). -/
theorem inv_val_eq_of_mul_self_eq_neg_one {J : Matrix n n R} [HasFaithfulSMulForm J]
    (hJ : J * J = -1) (g : GU J) : (g⁻¹.1 : Matrix n n R) =
      -(((similitude J g)⁻¹ : Rˣ) : R) • (J * (g.1 : Matrix n n R)ᴴ * J) := by
  set X := -(((similitude J g)⁻¹ : Rˣ) : R) • (J * g.1.valᴴ * J)
  have hmul : g.1.val * X = 1 := by
    simp only [X, Matrix.mul_smul, neg_smul, Matrix.mul_neg, ← Matrix.mul_assoc]
    rw [mul_form_mul_conjTranspose, Matrix.smul_mul, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, hJ]; simp
  simpa [Matrix.mul_assoc, Subgroup.coe_inv] using (congrArg (g⁻¹.1.val * ·) hmul).symm
/-- The unitary group $\mathrm{U}(J) \le \mathrm{GL}_n(R)$ associated to $J \in M_n(R)$. -/
def U (J : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g | IsUnitarySimilitude J g.val 1}; one_mem' := by simp [IsUnitarySimilitude]
  mul_mem' ha hb := by simpa using ha.mul hb
  inv_mem' {g} hg := by simpa using
    isUnitarySimilitude_unit_inv (show IsUnitarySimilitude J g.val ((1 : Rˣ) : R) from hg)
theorem U_def (J : Matrix n n R) : (U J : Set (GL n R)) = {g | g.val * J * g.valᴴ = J} := by
  ext g; simp [U, IsUnitarySimilitude]
@[simp, grind =] theorem mem_U_iff {J : Matrix n n R} {g : GL n R} :
    g ∈ U J ↔ (g : Matrix n n R) * J * (g : Matrix n n R)ᴴ = J := by
  change IsUnitarySimilitude J g.val 1 ↔ _; simp
@[simp] theorem U_neg (J : Matrix n n R) : U (-J) = U J := by ext g; simp [mem_U_iff]
/-- Every unitary element lies in the similitude unitary group with multiplier $1$. -/
theorem U_le_GU (J : Matrix n n R) : U J ≤ GU J := fun _ hg ↦ ⟨1, by simp, by simpa using hg⟩
/-- Membership in `U J` is equivalent to membership in `GU J` with unit similitude. -/
theorem mem_U_iff_mem_GU_and_similitude_eq_one {J : Matrix n n R} [HasFaithfulSMulForm J]
    {g : GL n R} : g ∈ U J ↔ ∃ hg : g ∈ GU J, similitude J ⟨g, hg⟩ = 1 :=
  ⟨fun hg ↦ ⟨U_le_GU J hg, (similitude_eq_iff _ 1).mpr (by simpa using hg)⟩,
    fun ⟨hg, hsim⟩ ↦ mem_U_iff.mpr (by simpa using (similitude_eq_iff ⟨g, hg⟩ 1).mp hsim)⟩
/-- The kernel of `similitude J` is the preimage of `U J` in `GU J`. -/
theorem ker_similitude_eq_comap_U (J : Matrix n n R) [HasFaithfulSMulForm J] :
    (similitude J).ker = (U J).comap (GU J).subtype := by
  ext g; rw [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
    similitude_eq_iff, Units.val_one, one_smul, mem_U_iff]
/-- For $J = I_n$, `U 1` coincides with Mathlib's `unitarySubgroup (GL n R)`. -/
@[simp] theorem U_one_eq_unitarySubgroup : U (1 : Matrix n n R) = unitarySubgroup (GL n R) := by
  ext g; rw [mem_U_iff, Matrix.mul_one, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
/-- Membership in `U 1` agrees with `Matrix.unitaryGroup n R`. -/
theorem mem_U_one_iff_mem_unitaryGroup {g : GL n R} :
    g ∈ U (1 : Matrix n n R) ↔ (g : Matrix n n R) ∈ Matrix.unitaryGroup n R := by
  rw [U_one_eq_unitarySubgroup, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup]
end GeneralGU
/-! ### Base-Change Functoriality along Star-Preserving Ring Homomorphisms -/
section BaseChange
private lemma map_isUnitarySimilitude {n R S F : Type*} [Fintype n] [CommRing R] [StarRing R]
    [CommRing S] [StarRing S] [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) {J g : Matrix n n R} {μ : R} (hg : IsUnitarySimilitude J g μ) :
    IsUnitarySimilitude (J.map f) (g.map f) (f μ) := by rw [isUnitarySimilitude_iff] at hg ⊢; (
  have hH : (g.map f)ᴴ = gᴴ.map f := by ext i j; simp [conjTranspose_apply, map_star]
  have h := congrArg (fun M : Matrix n n R ↦ M.map f) hg
  rw [Matrix.map_mul, Matrix.map_mul, ← hH] at h; rw [h]; ext i j; simp [Matrix.smul_apply])
variable {n : Type*} [Fintype n] [DecidableEq n]
  {R S : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
/-- Base-change homomorphism $\mathrm{GU}(J) \to \mathrm{GU}(J.\mathrm{map}\,f)$. -/
def GU.map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) (J : Matrix n n R) : GU J →* GU (J.map f) where
  toFun g := ⟨GeneralLinearGroup.map (f : R →+* S) g.1, let ⟨μ, hμs, hμ⟩ := g.2
    ⟨Units.map (f : R →+* S).toMonoidHom μ,
      show star (f (μ : R)) = f (μ : R) by rw [← map_star, hμs], map_isUnitarySimilitude f hμ⟩⟩
  map_one' := Subtype.ext (map_one _); map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
@[simp] theorem GU.coe_map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) (J : Matrix n n R) (g : GU J) :
    ((GU.map f J g).1 : Matrix n n S) = (g.1 : Matrix n n R).map f := (rfl)
@[simp] theorem similitude_map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) (J : Matrix n n R) [HasFaithfulSMulForm J] [HasFaithfulSMulForm (J.map f)] (g : GU J) :
    similitude (J.map f) (GU.map f J g) = Units.map (f : R →+* S).toMonoidHom (similitude J g) := by
  rw [similitude_eq_iff, GU.coe_map]; exact map_isUnitarySimilitude f (mul_form_mul_conjTranspose g)
/-- Base-change homomorphism $\mathrm{U}(J) \to \mathrm{U}(J.\mathrm{map}\,f)$. -/
def U.map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) (J : Matrix n n R) : U J →* U (J.map f) where
  toFun g := ⟨GeneralLinearGroup.map (f : R →+* S) g.1,
    show IsUnitarySimilitude (J.map f) ((g.1 : Matrix n n R).map f) 1 by
      simpa [map_one] using map_isUnitarySimilitude f g.2⟩
  map_one' := Subtype.ext (map_one _); map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
@[simp] theorem U.coe_map {F : Type*} [FunLike F R S] [RingHomClass F R S] [StarHomClass F R S]
    (f : F) (J : Matrix n n R) (g : U J) :
    ((U.map f J g).1 : Matrix n n S) = (g.1 : Matrix n n R).map f := (rfl)
end BaseChange
/-! ### Split-Prime Product Ring `SwapProd R` and Explicit `GU`/`U` Isomorphisms -/
/-- Product carrier $R \times R$ with coordinate-swapping star $\overline{(a, b)} = (b, a)$. -/
structure SwapProd (R : Type*) where
  /-- Underlying pair in $R \times R$. -/
  toProd : R × R
namespace SwapProd
section Basic
variable {R : Type*}
/-- First coordinate of `SwapProd R`. -/
abbrev fst (x : SwapProd R) : R := x.toProd.1
/-- Second coordinate of `SwapProd R`. -/
abbrev snd (x : SwapProd R) : R := x.toProd.2
@[ext] theorem ext {x y : SwapProd R} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr; exact Prod.ext h₁ h₂
/-- Coordinate-swapping `Star` instance $\overline{(a, b)} = (b, a)$. -/
instance instStar : Star (SwapProd R) := ⟨fun x ↦ ⟨x.toProd.swap⟩⟩
@[simp] theorem fst_star (x : SwapProd R) : (star x).fst = x.snd := (rfl)
@[simp] theorem snd_star (x : SwapProd R) : (star x).snd = x.fst := (rfl)
@[simp] theorem star_eq_self_iff {x : SwapProd R} : star x = x ↔ x.fst = x.snd :=
  ⟨fun h ↦ (congrArg fst h).symm, fun h ↦ ext h.symm h⟩
/-- Combine two matrices over $R$ into a matrix over `SwapProd R`. -/
def pairMatrix {m n : Type*} (A B : Matrix m n R) : Matrix m n (SwapProd R) :=
  Matrix.of fun i j ↦ ⟨(A i j, B i j)⟩
@[simp] theorem fst_pairMatrix {m n} (A B : Matrix m n R) (i) (j) :
    (pairMatrix A B i j).fst = A i j := (rfl)
@[simp] theorem snd_pairMatrix {m n} (A B : Matrix m n R) (i) (j) :
    (pairMatrix A B i j).snd = B i j := (rfl)
@[simp] theorem conjTranspose_pairMatrix {m n : Type*} (A B : Matrix m n R) :
    (pairMatrix A B)ᴴ = pairMatrix Bᵀ Aᵀ := by ext i j <;> rfl
end Basic
section Ring
variable {R : Type*} [CommRing R]
/-- Componentwise commutative ring structure on `SwapProd R` pulled back from `R × R`. -/
instance instCommRing : CommRing (SwapProd R) :=
  let _ : Zero (SwapProd R) := ⟨⟨0⟩⟩; let _ : One (SwapProd R) := ⟨⟨1⟩⟩
  let _ : Add (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd + y.toProd⟩⟩
  let _ : Mul (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd * y.toProd⟩⟩
  let _ : Neg (SwapProd R) := ⟨fun x ↦ ⟨-x.toProd⟩⟩
  let _ : Sub (SwapProd R) := ⟨fun x y ↦ ⟨x.toProd - y.toProd⟩⟩
  let _ : SMul ℕ (SwapProd R) := ⟨fun n x ↦ ⟨n • x.toProd⟩⟩
  let _ : SMul ℤ (SwapProd R) := ⟨fun z x ↦ ⟨z • x.toProd⟩⟩
  let _ : Pow (SwapProd R) ℕ := ⟨fun x n ↦ ⟨x.toProd ^ n⟩⟩
  let _ : NatCast (SwapProd R) := ⟨fun n ↦ ⟨n⟩⟩; let _ : IntCast (SwapProd R) := ⟨fun z ↦ ⟨z⟩⟩
  Function.Injective.commRing toProd (fun x y h ↦ by cases x; cases y; congr) rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Coordinate-swapping `StarRing` structure on `SwapProd R`. -/
instance instStarRing : StarRing (SwapProd R) where
  star_involutive _ := by ext <;> rfl
  star_mul _ _ := by ext <;> exact mul_comm _ _
  star_add _ _ := by ext <;> rfl
/-- Explicit ring equivalence `SwapProd R ≃+* R × R`. -/
def ringEquivProd : SwapProd R ≃+* R × R where
  toFun := toProd; invFun p := ⟨p⟩; left_inv x := by cases x; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
@[simp] theorem ringEquivProd_apply (x : SwapProd R) : ringEquivProd x = x.toProd := (rfl)
@[simp] theorem ringEquivProd_symm_apply (p : R × R) : ringEquivProd.symm p = ⟨p⟩ := (rfl)
/-- First-coordinate ring homomorphism $\mathrm{SwapProd}\,R \to R$. -/
def fstRingHom : SwapProd R →+* R := (RingHom.fst R R).comp ringEquivProd.toRingHom
/-- Second-coordinate ring homomorphism $\mathrm{SwapProd}\,R \to R$. -/
def sndRingHom : SwapProd R →+* R := (RingHom.snd R R).comp ringEquivProd.toRingHom
/-- Diagonal ring embedding $R \hookrightarrow \mathrm{SwapProd}\,R$, $r \mapsto (r, r)$. -/
def diagRingHom : R →+* SwapProd R := (RingHom.prod (RingHom.id R) (RingHom.id R)) |>
  fun f ↦ ringEquivProd.symm.toRingHom.comp f
@[simp] theorem fstRingHom_apply (x : SwapProd R) : fstRingHom x = x.fst := (rfl)
@[simp] theorem sndRingHom_apply (x : SwapProd R) : sndRingHom x = x.snd := (rfl)
@[simp] theorem fst_diagRingHom (r : R) : (diagRingHom r).fst = r := (rfl)
@[simp] theorem snd_diagRingHom (r : R) : (diagRingHom r).snd = r := (rfl)
@[simp] theorem star_diagRingHom (r : R) : star (diagRingHom r) = diagRingHom r := (rfl)
/-- Build a unit of `SwapProd R` from a pair of units of `R`. -/
def mkUnits (u v : Rˣ) : (SwapProd R)ˣ :=
  ⟨⟨(u.val, v.val)⟩, ⟨((u⁻¹ : Rˣ).val, (v⁻¹ : Rˣ).val)⟩,
    by ext <;> exact Units.mul_inv _, by ext <;> exact Units.inv_mul _⟩
@[simp] theorem star_mkUnits_diag (u : Rˣ) :
    star ((mkUnits u u : (SwapProd R)ˣ) : SwapProd R) = (mkUnits u u : SwapProd R) := by ext <;> rfl
@[simp] theorem map_fstRingHom_pairMatrix {m n : Type*} (A B : Matrix m n R) :
    (pairMatrix A B).map (fstRingHom (R := R)) = A := by ext i j; rfl
@[simp] theorem pairMatrix_one {n : Type*} [DecidableEq n] :
    pairMatrix (1 : Matrix n n R) (1 : Matrix n n R) = 1 := by
  ext i j <;> by_cases h : i = j <;>
    simp only [fst_pairMatrix, snd_pairMatrix, Matrix.one_apply, h, ↓reduceIte] <;> rfl
@[simp] theorem pairMatrix_mul {l m n : Type*} [Fintype m]
    (A₁ B₁ : Matrix l m R) (A₂ B₂ : Matrix m n R) :
    pairMatrix A₁ B₁ * pairMatrix A₂ B₂ = pairMatrix (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  · change fstRingHom (∑ k, pairMatrix A₁ B₁ i k * pairMatrix A₂ B₂ k j) = (A₁ * A₂) i j
    rw [map_sum]; simp only [map_mul, fstRingHom_apply, fst_pairMatrix, Matrix.mul_apply]
  · change sndRingHom (∑ k, pairMatrix A₁ B₁ i k * pairMatrix A₂ B₂ k j) = (B₁ * B₂) i j
    rw [map_sum]; simp only [map_mul, sndRingHom_apply, snd_pairMatrix, Matrix.mul_apply]
/-- Combine two elements of `GL n R` into an element of `GL n (SwapProd R)`. -/
def pairGL {n : Type*} [Fintype n] [DecidableEq n] (g₁ g₂ : GL n R) : GL n (SwapProd R) :=
  ⟨pairMatrix g₁.val g₂.val, pairMatrix (g₁⁻¹ : GL n R).val (g₂⁻¹ : GL n R).val,
    by rw [pairMatrix_mul, Units.mul_inv, Units.mul_inv, pairMatrix_one],
    by rw [pairMatrix_mul, Units.inv_mul, Units.inv_mul, pairMatrix_one]⟩
@[simp] theorem coe_pairGL {n : Type*} [Fintype n] [DecidableEq n] (g₁ g₂ : GL n R) :
    (pairGL g₁ g₂ : Matrix n n (SwapProd R)) = pairMatrix g₁.val g₂.val := (rfl)
@[simp] theorem map_fstRingHom_pairGL {n : Type*} [Fintype n] [DecidableEq n] (g₁ g₂ : GL n R) :
    GeneralLinearGroup.map (fstRingHom (R := R)) (pairGL g₁ g₂) = g₁ := by ext i j; rfl
/-- Canonical skew-Hermitian matrix $J = (J_1, -J_1^{\mathsf{T}})$ over `SwapProd R`. -/
def skewForm {n : Type*} (J₁ : Matrix n n R) : Matrix n n (SwapProd R) := pairMatrix J₁ (-J₁ᵀ)
theorem skewForm_def {n : Type*} (J₁ : Matrix n n R) : skewForm J₁ = pairMatrix J₁ (-J₁ᵀ) := (rfl)
@[simp] theorem conjTranspose_skewForm {n : Type*} (J₁ : Matrix n n R) :
    (skewForm J₁)ᴴ = -skewForm J₁ := by
  ext i j; · change -(J₁ i j) = -(J₁ i j); rfl
  · change J₁ j i = -(-(J₁ j i)); exact (neg_neg _).symm
end Ring
end SwapProd
section SplitPrimeIsom
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
private def transposeGL (g : GL n R) : GL n R :=
  ⟨g.valᵀ, (g⁻¹ : GL n R).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
/-- Faithful scalar multiplication for `SwapProd.skewForm J₁` when $J_1 \in \mathrm{GL}_n(R)$. -/
instance instHasFaithfulSMulFormSkewForm [Nonempty n] (J₁ : GL n R) :
    HasFaithfulSMulForm (SwapProd.skewForm (J₁ : Matrix n n R)) := ⟨fun {a b} h ↦ by
  have hfst : a.fst • J₁.val = b.fst • J₁.val :=
    Matrix.ext fun i j ↦ congrArg SwapProd.fst (congrFun (congrFun h i) j)
  have hsnd : a.snd • (transposeGL J₁).val = b.snd • (transposeGL J₁).val := by
    ext i j
    have hij : a.snd * (-(J₁.val j i)) = b.snd * (-(J₁.val j i)) :=
      congrArg SwapProd.snd (congrFun (congrFun h i) j)
    simpa [mul_neg, neg_inj, transposeGL] using hij
  exact SwapProd.ext ((HasFaithfulSMulForm.of_isUnit J₁.isUnit).eq_of_smul_eq hfst)
    ((HasFaithfulSMulForm.of_isUnit (transposeGL J₁).isUnit).eq_of_smul_eq hsnd)⟩
/-- Companion matrix $g^- = \nu\,J_1^{\mathsf{T}} (g^+)^{-{\mathsf{T}}} (J_1^{\mathsf{T}})^{-1}$. -/
def splitCompanionGL (J₁ g₁ : GL n R) (ν : Rˣ) : GL n R :=
  Units.map (scalar n).toMonoidHom ν * transposeGL J₁ * transposeGL g₁⁻¹ * transposeGL J₁⁻¹
private lemma coe_splitCompanionGL (J₁ g₁ : GL n R) (ν : Rˣ) :
    (splitCompanionGL J₁ g₁ ν : Matrix n n R) =
      (ν : R) • (J₁.valᵀ * (g₁⁻¹ : GL n R).valᵀ * (J₁⁻¹ : GL n R).valᵀ) := by
  have hsc : (Units.map (scalar n).toMonoidHom ν : Matrix n n R) = (ν : R) • 1 := by
    change scalar n (ν : R) = _; rw [scalar_apply, ← smul_one_eq_diagonal]
  simp only [splitCompanionGL, Units.val_mul, hsc, transposeGL,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
private lemma split_companion_similitude (J₁ g₁ : GL n R) (ν : Rˣ) :
    IsUnitarySimilitude (SwapProd.skewForm J₁.val)
      (SwapProd.pairGL g₁ (splitCompanionGL J₁ g₁ ν)).val (SwapProd.diagRingHom (ν : R)) := by
  have hsmul : ∀ {A B : Matrix n n R}, SwapProd.diagRingHom (ν : R) • SwapProd.pairMatrix A B =
      SwapProd.pairMatrix ((ν : R) • A) ((ν : R) • B) := fun {A B} ↦ by ext i j <;> rfl
  rw [isUnitarySimilitude_iff, SwapProd.coe_pairGL, SwapProd.skewForm_def, SwapProd.pairMatrix_mul,
    SwapProd.conjTranspose_pairMatrix, SwapProd.pairMatrix_mul, hsmul]
  have hval := coe_splitCompanionGL J₁ g₁ ν
  have h1 : g₁.val * J₁.val * (splitCompanionGL J₁ g₁ ν).valᵀ = (ν : R) • J₁.val := by
    rw [hval, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, transpose_transpose, Matrix.mul_smul]; congr 1
    simp [Matrix.mul_assoc]
  have hJJ : (J₁⁻¹ : GL n R).valᵀ * J₁.valᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have hgg : (g₁⁻¹ : GL n R).valᵀ * g₁.valᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have h2 : (splitCompanionGL J₁ g₁ ν).val * (-J₁.valᵀ) * g₁.valᵀ = (ν : R) • (-J₁.valᵀ) := by
    rw [hval, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]; congr 2
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (J₁⁻¹ : GL n R).valᵀ, hJJ, Matrix.one_mul, hgg, Matrix.mul_one]
  rw [h1, h2]
private lemma snd_eq_splitCompanionGL_of_similitude (J₁ g₁ g₂ : GL n R) (ν : Rˣ)
    (h : IsUnitarySimilitude (SwapProd.skewForm J₁.val) (SwapProd.pairGL g₁ g₂).val
      (SwapProd.diagRingHom (ν : R))) : g₂ = splitCompanionGL J₁ g₁ ν := by
  have hsmul : SwapProd.diagRingHom (ν : R) • SwapProd.skewForm J₁.val =
      SwapProd.pairMatrix ((ν : R) • J₁.val) ((ν : R) • (-J₁.valᵀ)) := by ext i j <;> rfl
  rw [isUnitarySimilitude_iff, SwapProd.coe_pairGL, hsmul, SwapProd.skewForm_def,
    SwapProd.pairMatrix_mul, SwapProd.conjTranspose_pairMatrix, SwapProd.pairMatrix_mul] at h
  have hfst : g₁.val * J₁.val * g₂.valᵀ = (ν : R) • J₁.val := by
    simpa only [SwapProd.map_fstRingHom_pairMatrix] using
      congrArg (fun M ↦ M.map (SwapProd.fstRingHom (R := R))) h
  have hg2T : g₂.valᵀ = (ν : R) • ((J₁⁻¹ : GL n R).val * (g₁⁻¹ : GL n R).val * J₁.val) := by
    have hmul := congrArg (fun M ↦ (J₁⁻¹ : GL n R).val * (g₁⁻¹ : GL n R).val * M) hfst
    simpa [Matrix.mul_assoc, Matrix.mul_smul] using hmul
  apply Units.ext; rw [← transpose_transpose g₂.val, hg2T, transpose_smul, transpose_mul,
    transpose_mul, ← Matrix.mul_assoc, coe_splitCompanionGL]
/-- **Split-prime similitude unitary isomorphism**: $\mathrm{GU}(J_1, -J_1^{\mathsf{T}}) \simeq_*
\mathrm{GL}_n(R) \times R^\times$ for $J_1 \in \mathrm{GL}_n(R)$ ($n$ nonempty). -/
noncomputable def guSwapProdMulEquiv [Nonempty n] (J₁ : GL n R) :
    GU (SwapProd.skewForm (J₁ : Matrix n n R)) ≃* GL n R × Rˣ where
  toFun g := (GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1,
    Units.map (SwapProd.fstRingHom (R := R)).toMonoidHom (similitude (SwapProd.skewForm J₁.val) g))
  invFun p := ⟨SwapProd.pairGL p.1 (splitCompanionGL J₁ p.1 p.2), ⟨SwapProd.mkUnits p.2 p.2,
    SwapProd.star_mkUnits_diag p.2, split_companion_similitude J₁ p.1 p.2⟩⟩
  left_inv g := Subtype.ext <| by
    set g₁ := GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1
    set g₂ := GeneralLinearGroup.map (SwapProd.sndRingHom (R := R)) g.1
    have hg_pair : g.1 = SwapProd.pairGL g₁ g₂ := by apply Units.ext; ext i j <;> rfl
    set μ := similitude (SwapProd.skewForm J₁.val) g
    set ν := Units.map (SwapProd.fstRingHom (R := R)).toMonoidHom μ
    have hμ_diag : (μ : SwapProd R) = SwapProd.diagRingHom (ν : R) :=
      SwapProd.ext rfl (SwapProd.star_eq_self_iff.mp (star_similitude g)).symm
    have hsim : IsUnitarySimilitude (SwapProd.skewForm J₁.val) (SwapProd.pairGL g₁ g₂).val
        (SwapProd.diagRingHom (ν : R)) := by
      rw [isUnitarySimilitude_iff, ← hg_pair, ← hμ_diag]; exact mul_form_mul_conjTranspose g
    rw [snd_eq_splitCompanionGL_of_similitude J₁ g₁ g₂ ν hsim] at hg_pair; exact hg_pair.symm
  right_inv := fun ⟨g₁, ν⟩ ↦ Prod.ext (SwapProd.map_fstRingHom_pairGL g₁ _) <| by
    have hsim : similitude (SwapProd.skewForm J₁.val)
        ⟨SwapProd.pairGL g₁ (splitCompanionGL J₁ g₁ ν),
          ⟨SwapProd.mkUnits ν ν, SwapProd.star_mkUnits_diag ν,
            split_companion_similitude J₁ g₁ ν⟩⟩ = SwapProd.mkUnits ν ν :=
      (similitude_eq_iff _ _).mpr (split_companion_similitude J₁ g₁ ν)
    change Units.map (SwapProd.fstRingHom (R := R)).toMonoidHom _ = ν; rw [hsim]; rfl
  map_mul' a b := Prod.ext (map_mul (GeneralLinearGroup.map (SwapProd.fstRingHom (R := R))) a.1 b.1)
    (by change Units.map (SwapProd.fstRingHom (R := R)).toMonoidHom
          (similitude (SwapProd.skewForm J₁.val) (a * b)) = _; rw [map_mul, map_mul]; rfl)
@[simp] theorem guSwapProdMulEquiv_apply_fst [Nonempty n] (J₁ : GL n R)
    (g : GU (SwapProd.skewForm (J₁ : Matrix n n R))) : (guSwapProdMulEquiv J₁ g).1 =
      GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1 := (rfl)
@[simp] theorem guSwapProdMulEquiv_apply_snd [Nonempty n] (J₁ : GL n R)
    (g : GU (SwapProd.skewForm (J₁ : Matrix n n R))) : (guSwapProdMulEquiv J₁ g).2 =
      Units.map (SwapProd.fstRingHom (R := R)).toMonoidHom
        (similitude (SwapProd.skewForm J₁.val) g) := (rfl)
@[simp] theorem guSwapProdMulEquiv_symm_coe [Nonempty n] (J₁ : GL n R) (p : GL n R × Rˣ) :
    ((guSwapProdMulEquiv J₁).symm p).1 =
      SwapProd.pairGL p.1 (splitCompanionGL J₁ p.1 p.2) := (rfl)
/-- Split-prime isomorphism $\mathrm{U}(J_1, -J_1^{\mathsf{T}}) \simeq_* \mathrm{GL}_n(R)$. -/
def uSwapProdMulEquiv (J₁ : GL n R) : U (SwapProd.skewForm (J₁ : Matrix n n R)) ≃* GL n R where
  toFun g := GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1
  invFun g₁ := ⟨SwapProd.pairGL g₁ (splitCompanionGL J₁ g₁ 1), show IsUnitarySimilitude _ _ 1 by
    simpa [show SwapProd.diagRingHom (1 : R) = 1 from rfl] using split_companion_similitude J₁ g₁ 1⟩
  left_inv g := Subtype.ext <| by
    set g₁ := GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1
    set g₂ := GeneralLinearGroup.map (SwapProd.sndRingHom (R := R)) g.1
    have hg_pair : g.1 = SwapProd.pairGL g₁ g₂ := by apply Units.ext; ext i j <;> rfl
    have hsim : IsUnitarySimilitude (SwapProd.skewForm J₁.val) (SwapProd.pairGL g₁ g₂).val
        (SwapProd.diagRingHom ((1 : Rˣ) : R)) := by rw [isUnitarySimilitude_iff, ← hg_pair]; (
      simpa [show SwapProd.diagRingHom (1 : R) = 1 from rfl] using (mem_U_iff.mp g.2))
    rw [snd_eq_splitCompanionGL_of_similitude J₁ g₁ g₂ 1 hsim] at hg_pair; exact hg_pair.symm
  right_inv g₁ := SwapProd.map_fstRingHom_pairGL g₁ _
  map_mul' a b := map_mul (GeneralLinearGroup.map (SwapProd.fstRingHom (R := R))) a.1 b.1
@[simp] theorem uSwapProdMulEquiv_apply (J₁ : GL n R)
    (g : U (SwapProd.skewForm (J₁ : Matrix n n R))) :
    uSwapProdMulEquiv J₁ g = GeneralLinearGroup.map (SwapProd.fstRingHom (R := R)) g.1 := (rfl)
@[simp] theorem uSwapProdMulEquiv_symm_coe (J₁ : GL n R) (g₁ : GL n R) :
    ((uSwapProdMulEquiv J₁).symm g₁).1 = SwapProd.pairGL g₁ (splitCompanionGL J₁ g₁ 1) := (rfl)
end SplitPrimeIsom
/-! ### Standard Skew-Hermitian Forms, Doubling Embeddings, and Parabolic Subgroups -/
private def fin1Sum1 : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
private def fin2Sum2 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
private def fin3Sum3 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
private def fin2Sum4 : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
private def fin4Sum2 : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
private def perm4 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
private def perm6 : Equiv.Perm (Fin 6) := ⟨![0, 3, 1, 2, 4, 5], ![0, 2, 3, 1, 4, 5],
  fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
private def embedEquiv4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := fin2Sum2.trans perm4
private def embedEquiv6 : Fin 2 ⊕ Fin 4 ≃ Fin 6 := fin2Sum4.trans perm6
private def J₁₁ (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
/-- Split skew-Hermitian form $J_{2,2} = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$. -/
def J₂₂ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  (fromBlocks (0 : Matrix (Fin 2) (Fin 2) R) 1 (-1) 0).submatrix fin2Sum2.symm fin2Sum2.symm
/-- Split skew-Hermitian form $J_{3,3} = \begin{pmatrix} 0 & I_3 \\ -I_3 & 0 \end{pmatrix}$. -/
def J₃₃ (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  (fromBlocks (0 : Matrix (Fin 3) (Fin 3) R) 1 (-1) 0).submatrix fin3Sum3.symm fin3Sum3.symm
section ConcreteFormsAndDoubling
variable {R : Type*} [CommRing R]
private lemma submatrix_neg_apply {l m n o : Type*} (A : Matrix m n R) (r : l → m) (c : o → n) :
    (-A).submatrix r c = -A.submatrix r c := rfl
private lemma submatrix_smul_apply {l m n o : Type*} (a : R) (A : Matrix m n R)
    (r : l → m) (c : o → n) : (a • A).submatrix r c = a • A.submatrix r c := rfl
private lemma submatrix_add_apply {l m n o : Type*} (A B : Matrix m n R) (r : l → m) (c : o → n) :
    A.submatrix r c + B.submatrix r c = (A + B).submatrix r c := rfl
private lemma J₁₁_eq_fromBlocks : J₁₁ R =
    (fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) 1 (-1) 0).submatrix fin1Sum1.symm fin1Sum1.symm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J₁₁, fin1Sum1, finSumFinEquiv, Fin.addCases]
theorem J₂₂_apply (i j : Fin 4) : J₂₂ R i j = if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [J₂₂, fin2Sum2, finSumFinEquiv, Fin.addCases]
/-- `J₂₂ R` equals `-TauCeti.JFin 2 R`. -/
theorem J₂₂_eq_neg_JFin : J₂₂ R = -TauCeti.JFin 2 R := by
  ext i j; rw [J₂₂_apply, Matrix.neg_apply, TauCeti.JFin_two_eq]
  fin_cases i <;> fin_cases j <;> norm_num
private lemma splitJ_mul_self (k : ℕ) :
    fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
        (-1 : Matrix (Fin k) (Fin k) R) 0 *
      fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 (-1) 0 = -1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp
private lemma splitJ_conjTranspose [StarRing R] (k : ℕ) :
    (fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
      (-1 : Matrix (Fin k) (Fin k) R) 0)ᴴ =
      -fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 (-1) 0 := by
  rw [fromBlocks_conjTranspose, fromBlocks_neg]; simp
@[simp] theorem J₂₂_mul_self : J₂₂ R * J₂₂ R = -1 := by
  rw [J₂₂, submatrix_mul_equiv, splitJ_mul_self 2, submatrix_neg_apply, submatrix_one_equiv]
@[simp] theorem conjTranspose_J₂₂ [StarRing R] : (J₂₂ R)ᴴ = -J₂₂ R := by
  rw [J₂₂, conjTranspose_submatrix, splitJ_conjTranspose 2, submatrix_neg_apply]
/-- Faithful scalar multiplication for `J₂₂ R`. -/
instance instHasFaithfulSMulFormJ₂₂ : HasFaithfulSMulForm (J₂₂ R) :=
  HasFaithfulSMulForm.of_exists_isUnit_entry ⟨0, 2, by simp [J₂₂_apply]⟩
theorem J₃₃_apply (i j : Fin 6) :
    J₃₃ R i j = if i.val + 3 = j.val then 1 else if j.val + 3 = i.val then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [J₃₃, fin3Sum3, finSumFinEquiv, Fin.addCases]
@[simp] theorem J₃₃_mul_self : J₃₃ R * J₃₃ R = -1 := by
  rw [J₃₃, submatrix_mul_equiv, splitJ_mul_self 3, submatrix_neg_apply, submatrix_one_equiv]
@[simp] theorem conjTranspose_J₃₃ [StarRing R] : (J₃₃ R)ᴴ = -J₃₃ R := by
  rw [J₃₃, conjTranspose_submatrix, splitJ_conjTranspose 3, submatrix_neg_apply]
/-- Faithful scalar multiplication for `J₃₃ R`. -/
instance instHasFaithfulSMulFormJ₃₃ : HasFaithfulSMulForm (J₃₃ R) :=
  HasFaithfulSMulForm.of_exists_isUnit_entry ⟨0, 3, by simp [J₃₃_apply]⟩
/-- Signature-$(3,1)$ form $\zeta_{3,1}(\zeta_0) =
\begin{pmatrix} 0 & 0 & 1 \\ 0 & \zeta_0 & 0 \\ -1 & 0 & 0 \end{pmatrix} \in M_4(R)$. -/
def ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  (fromBlocks (J₁₁ R) 0 0 ζ₀).submatrix embedEquiv4.symm embedEquiv4.symm
theorem ζ₃₁_apply (ζ₀ : Matrix (Fin 2) (Fin 2) R) (i j : Fin 4) :
    ζ₃₁ ζ₀ i j = if i = 0 ∧ j = 3 then 1 else if i = 3 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then ζ₀ 0 0 else if i = 1 ∧ j = 2 then ζ₀ 0 1
      else if i = 2 ∧ j = 1 then ζ₀ 1 0 else if i = 2 ∧ j = 2 then ζ₀ 1 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [ζ₃₁, J₁₁, embedEquiv4, fin2Sum2, perm4, finSumFinEquiv, Fin.addCases]
/-- `ζ₃₁ ζ₀` is skew-Hermitian whenever `ζ₀` is skew-Hermitian. -/
theorem conjTranspose_ζ₃₁ [StarRing R] {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    (ζ₃₁ ζ₀)ᴴ = -ζ₃₁ ζ₀ := by
  have hJ11 : (J₁₁ R)ᴴ = -J₁₁ R := by
    rw [J₁₁_eq_fromBlocks, conjTranspose_submatrix, splitJ_conjTranspose 1, submatrix_neg_apply]
  rw [ζ₃₁, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
    hJ11, hζ, ← submatrix_neg_apply, fromBlocks_neg, neg_zero]
/-- Faithful scalar multiplication for `ζ₃₁ ζ₀`. -/
instance instHasFaithfulSMulFormZeta31 (ζ₀ : Matrix (Fin 2) (Fin 2) R) :
    HasFaithfulSMulForm (ζ₃₁ ζ₀) :=
  HasFaithfulSMulForm.of_exists_isUnit_entry ⟨0, 3, by simp [ζ₃₁_apply]⟩
private def blockDiagEquiv {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] (e : a ⊕ b ≃ c) (g₁ : GL a R) (g₂ : GL b R) :
    GL c R := ⟨(fromBlocks g₁.val 0 0 g₂.val).submatrix e.symm e.symm,
  (fromBlocks (g₁⁻¹ : GL a R).val 0 0 (g₂⁻¹ : GL b R).val).submatrix e.symm e.symm,
  by simp [submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_one],
  by simp [submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_one]⟩
private lemma blockDiagEquiv_mul {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] (e : a ⊕ b ≃ c) (g₁ h₁ : GL a R)
    (g₂ h₂ : GL b R) : blockDiagEquiv e (g₁ * h₁) (g₂ * h₂) =
      blockDiagEquiv e g₁ g₂ * blockDiagEquiv e h₁ h₂ := by
  apply Units.ext; simp [blockDiagEquiv, submatrix_mul_equiv, fromBlocks_multiply]
private lemma blockDiagEquiv_inj {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [Fintype c] [DecidableEq b] [DecidableEq c] (e : a ⊕ b ≃ c) (S : GL c R)
    {g₁ h₁ : GL a R} {g₂ h₂ : GL b R}
    (h : S⁻¹ * blockDiagEquiv e g₁ g₂ * S = S⁻¹ * blockDiagEquiv e h₁ h₂ * S) :
    g₁ = h₁ ∧ g₂ = h₂ := by
  have hbd : blockDiagEquiv e g₁ g₂ = blockDiagEquiv e h₁ h₂ := by
    calc blockDiagEquiv e g₁ g₂ = S * (S⁻¹ * blockDiagEquiv e g₁ g₂ * S) * S⁻¹ := by
          simp [mul_assoc]
      _ = _ := by rw [h]; simp [mul_assoc]
  have hfb : fromBlocks g₁.val 0 0 g₂.val = fromBlocks h₁.val 0 0 h₂.val := by
    ext x y; simpa [blockDiagEquiv] using
      congrFun (congrFun (congrArg (fun g : GL c R ↦ (g : Matrix c c R)) hbd) (e x)) (e y)
  exact ⟨Units.ext (fromBlocks_inj.mp hfb).1, Units.ext (fromBlocks_inj.mp hfb).2.2.2⟩
/-- Block-diagonal $4 \times 4$ matrix $\mathrm{diag}(A, B)$ from $A, B \in M_2(R)$. -/
def blockDiag22 (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  (fromBlocks A 0 0 B).submatrix fin2Sum2.symm fin2Sum2.symm
theorem blockDiag22_def (A B : Matrix (Fin 2) (Fin 2) R) : blockDiag22 A B = (fromBlocks A 0 0 B
    ).submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm := by rw [blockDiag22]; rfl
/-- Block-diagonal $6 \times 6$ matrix $\mathrm{diag}(A, B)$ from $A \in M_4(R)$, $B \in M_2(R)$. -/
def blockDiag42 (A : Matrix (Fin 4) (Fin 4) R) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 6) (Fin 6) R := (fromBlocks A 0 0 B).submatrix fin4Sum2.symm fin4Sum2.symm
theorem blockDiag42_def (A : Matrix (Fin 4) (Fin 4) R) (B : Matrix (Fin 2) (Fin 2) R) :
    blockDiag42 A B = (fromBlocks A 0 0 B).submatrix (finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6).symm
      (finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6).symm := by rw [blockDiag42]; rfl
/-- Embed $M \in M_4(R)$ on coordinates $\{1, 2, 4, 5\}$ of `Fin 6` with $1$ at $(0, 0), (3, 3)$. -/
def embed22Mat (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 M).submatrix embedEquiv6.symm embedEquiv6.symm
@[simp] theorem embed22Mat_one : embed22Mat (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  rw [embed22Mat, fromBlocks_one, submatrix_one_equiv]
@[simp] theorem embed22Mat_mul (M N : Matrix (Fin 4) (Fin 4) R) :
    embed22Mat M * embed22Mat N = embed22Mat (M * N) := by
  simp [embed22Mat, submatrix_mul_equiv, fromBlocks_multiply]
/-- The $4 \times 4$ Cayley doubling matrix $\mathcal{S}_0(\zeta_0)$. -/
def cayley22 [Invertible (2 : R)] (ζ₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  (fromBlocks 1 (-((⅟(2 : R)) • ζ₀)) (-1) (-((⅟(2 : R)) • ζ₀))).submatrix
    fin2Sum2.symm fin2Sum2.symm
theorem cayley22_def [Invertible (2 : R)] (ζ₀ : Matrix (Fin 2) (Fin 2) R) : cayley22 ζ₀ =
    (fromBlocks 1 (-((⅟(2 : R)) • ζ₀)) (-1) (-((⅟(2 : R)) • ζ₀))).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm := by rw [cayley22]; rfl
/-- Invertible $4 \times 4$ doubling matrix $\mathcal{S}_0(\zeta_0) \in \mathrm{GL}_4(R)$. -/
def cayley22GL [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R) : GL (Fin 4) R :=
  have hsum : ((⅟(2 : R)) • (1 : Matrix (Fin 2) (Fin 2) R)) + ((⅟(2 : R)) • 1) = 1 := by
    rw [← add_smul, invOf_two_add_invOf_two, one_smul]
  ⟨cayley22 ζ₀.val, (fromBlocks ((⅟(2 : R)) • 1) (-((⅟(2 : R)) • 1)) (-(ζ₀⁻¹ : GL (Fin 2) R).val)
    (-(ζ₀⁻¹ : GL (Fin 2) R).val)).submatrix fin2Sum2.symm fin2Sum2.symm,
    by simp [cayley22, submatrix_mul_equiv, fromBlocks_multiply, hsum, fromBlocks_one],
    by simp [cayley22, submatrix_mul_equiv, fromBlocks_multiply, hsum, fromBlocks_one]⟩
@[simp] theorem coe_cayley22GL [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R) :
    (cayley22GL ζ₀ : Matrix (Fin 4) (Fin 4) R) = cayley22 ζ₀.val := by rw [cayley22GL]
private lemma star_invOf_two [StarRing R] [Invertible (2 : R)] : star (⅟(2 : R)) = (⅟(2 : R)) := by
  have h0 : (2 : R) * star (⅟(2 : R)) = 1 := by
    have h := congrArg star (invOf_mul_self (2 : R)); rwa [star_mul, star_ofNat, star_one] at h
  calc star (⅟(2 : R)) = (⅟(2 : R) * 2) * star (⅟(2 : R)) := by rw [invOf_mul_self, one_mul]
    _ = ⅟(2 : R) := by rw [mul_assoc, h0, mul_one]
/-- **Exact $4 \times 4$ doubling form identity**: $\mathcal{S}_0(\zeta_0)\, J_{2,2}\,
\mathcal{S}_0(\zeta_0)^{\mathrm{H}} = \mathrm{diag}(\zeta_0, -\zeta_0)$. -/
theorem cayley22_mul_J₂₂_mul_conjTranspose [StarRing R] [Invertible (2 : R)]
    {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    cayley22 ζ₀ * J₂₂ R * (cayley22 ζ₀)ᴴ = blockDiag22 ζ₀ (-ζ₀) := by
  have hcH : (-((⅟(2 : R)) • ζ₀))ᴴ = (⅟(2 : R)) • ζ₀ := by
    rw [conjTranspose_neg, conjTranspose_smul, star_invOf_two, hζ, smul_neg, neg_neg]
  have hz : (⅟(2 : R)) • ζ₀ + (⅟(2 : R)) • ζ₀ = ζ₀ := by
    rw [← add_smul, invOf_two_add_invOf_two, one_smul]
  simp only [cayley22, J₂₂, blockDiag22, conjTranspose_submatrix, fromBlocks_conjTranspose,
    conjTranspose_one, conjTranspose_neg, hcH, submatrix_mul_equiv, fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, hz, neg_add_cancel, add_neg_cancel, ← neg_add]
private lemma conj_inv_isUnitarySimilitude {m : Type*} [Fintype m] [DecidableEq m] [StarRing R]
    {J D g : Matrix m m R} {S : GL m R} {μ : R} (hS : S.val * J * S.valᴴ = D)
    (hg : IsUnitarySimilitude D g μ) :
    IsUnitarySimilitude J ((S⁻¹ : GL m R).val * g * S.val) μ := by
  rw [isUnitarySimilitude_iff] at hg ⊢; have hSSH : S.valᴴ * (S⁻¹ : GL m R).valᴴ = 1 := by
    rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  have hSin : (S⁻¹ : GL m R).val * D * (S⁻¹ : GL m R).valᴴ = J := by
    rw [← hS]
    calc (S⁻¹ : GL m R).val * (S.val * J * S.valᴴ) * (S⁻¹ : GL m R).valᴴ
        = ((S⁻¹ : GL m R).val * S.val) * J * (S.valᴴ * (S⁻¹ : GL m R).valᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = J := by rw [Units.inv_mul, hSSH, Matrix.one_mul, Matrix.mul_one]
  calc ((S⁻¹ : GL m R).val * g * S.val) * J * ((S⁻¹ : GL m R).val * g * S.val)ᴴ
      = (S⁻¹ : GL m R).val * (g * (S.val * J * S.valᴴ) * gᴴ) * (S⁻¹ : GL m R).valᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = μ • J := by rw [hS, hg, Matrix.mul_smul, Matrix.smul_mul, hSin]
/-- Doubling embedding $\imath_0 : \mathrm{U}(\zeta_0)^2 \hookrightarrow \mathrm{U}(J_{2,2})$. -/
def doublingEmbed22 [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    U (ζ₀ : Matrix (Fin 2) (Fin 2) R) × U (ζ₀ : Matrix (Fin 2) (Fin 2) R) →* U (J₂₂ R) where
  toFun p := ⟨(cayley22GL ζ₀)⁻¹ * blockDiagEquiv fin2Sum2 p.1.1 p.2.1 * cayley22GL ζ₀,
    conj_inv_isUnitarySimilitude (cayley22_mul_J₂₂_mul_conjTranspose hζ) <| by
      rw [isUnitarySimilitude_iff, one_smul]; change blockDiag22 p.1.1.val p.2.1.val *
        blockDiag22 ζ₀.val (-ζ₀.val) * (blockDiag22 p.1.1.val p.2.1.val)ᴴ = _
      simp [blockDiag22, conjTranspose_submatrix, fromBlocks_conjTranspose,
        submatrix_mul_equiv, fromBlocks_multiply, mem_U_iff.mp p.1.2, mem_U_iff.mp p.2.2]⟩
  map_one' := Subtype.ext <| by
    have h1 : blockDiagEquiv fin2Sum2 (1 : GL (Fin 2) R) 1 = 1 :=
      Units.ext (by simp [blockDiagEquiv, fromBlocks_one])
    change (cayley22GL ζ₀)⁻¹ * blockDiagEquiv fin2Sum2 1 1 * cayley22GL ζ₀ = 1
    rw [h1, mul_one, inv_mul_cancel]
  map_mul' p q := Subtype.ext <| by
    change (cayley22GL ζ₀)⁻¹ * blockDiagEquiv fin2Sum2 (p.1.1 * q.1.1) (p.2.1 * q.2.1) *
      cayley22GL ζ₀ = _
    simp only [Subgroup.coe_mul, blockDiagEquiv_mul, mul_assoc, mul_inv_cancel_left]
@[simp] theorem doublingEmbed22_coe [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : U (ζ₀ : Matrix (Fin 2) (Fin 2) R) × U (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    ((doublingEmbed22 ζ₀ hζ p).1 : Matrix (Fin 4) (Fin 4) R) =
      ((cayley22GL ζ₀)⁻¹ : GL (Fin 4) R).val * blockDiag22 p.1.1.val p.2.1.val *
        cayley22 ζ₀.val := (rfl)
/-- `doublingEmbed22` is injective. -/
theorem doublingEmbed22_injective [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    Function.Injective (doublingEmbed22 ζ₀ hζ) := fun _ _ hpq ↦
  let ⟨h1, h2⟩ := blockDiagEquiv_inj fin2Sum2 (cayley22GL ζ₀) (congrArg Subtype.val hpq)
  Prod.ext (Subtype.ext h1) (Subtype.ext h2)
private lemma J₃₃_eq_perm_fromBlocks :
    J₃₃ R = (fromBlocks (J₁₁ R) 0 0 (J₂₂ R)).submatrix embedEquiv6.symm embedEquiv6.symm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J₃₃_apply, J₁₁, J₂₂_apply, embedEquiv6, fin2Sum4, perm6, finSumFinEquiv, Fin.addCases]
/-- Subgroup embedding $\jmath : \mathrm{U}(J_{2,2}) \hookrightarrow \mathrm{U}(J_{3,3})$. -/
def embed22To33 [StarRing R] : U (J₂₂ R) →* U (J₃₃ R) where
  toFun g := ⟨blockDiagEquiv embedEquiv6 1 g.1, by
    rw [mem_U_iff]; change embed22Mat g.1.val * J₃₃ R * (embed22Mat g.1.val)ᴴ = J₃₃ R
    simp [embed22Mat, J₃₃_eq_perm_fromBlocks, conjTranspose_submatrix, fromBlocks_conjTranspose,
      submatrix_mul_equiv, fromBlocks_multiply, mem_U_iff.mp g.2]⟩
  map_one' := Subtype.ext <| Units.ext <| by simp [blockDiagEquiv, fromBlocks_one]
  map_mul' a b := Subtype.ext <| by
    simpa using blockDiagEquiv_mul embedEquiv6 (1 : GL (Fin 2) R) 1 a.1 b.1
@[simp] theorem embed22To33_coe [StarRing R] (g : U (J₂₂ R)) :
    ((embed22To33 g).1 : Matrix (Fin 6) (Fin 6) R) = embed22Mat g.1.val := (rfl)
/-- `embed22To33` is injective. -/
theorem embed22To33_injective [StarRing R] : Function.Injective (embed22To33 (R := R)) :=
  fun a b h ↦ Subtype.ext <| (blockDiagEquiv_inj embedEquiv6 1 (g₁ := (1 : GL (Fin 2) R)) (h₁ := 1)
    (g₂ := a.1) (h₂ := b.1) <| by simpa using (show blockDiagEquiv embedEquiv6 1 a.1 =
      blockDiagEquiv embedEquiv6 1 b.1 from congrArg Subtype.val h)).2
/-- The $6 \times 6$ Garrett doubling matrix $\mathcal{S}(\zeta_0)$. -/
def cayley33 [Invertible (2 : R)] (ζ₀ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 6) (Fin 6) R :=
  embed22Mat (cayley22 ζ₀)
/-- Bundled invertible $6 \times 6$ doubling matrix $\mathcal{S}(\zeta_0) \in \mathrm{GL}_6(R)$. -/
def cayley33GL [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R) : GL (Fin 6) R :=
  blockDiagEquiv embedEquiv6 1 (cayley22GL ζ₀)
@[simp] theorem coe_cayley33GL [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R) :
    (cayley33GL ζ₀ : Matrix (Fin 6) (Fin 6) R) = cayley33 ζ₀.val := (rfl)
/-- **Exact $6 \times 6$ doubling form identity**: $\mathcal{S}(\zeta_0)\, J_{3,3}\,
\mathcal{S}(\zeta_0)^{\mathrm{H}} = \mathrm{diag}(\zeta_{3,1}(\zeta_0), -\zeta_0)$. -/
theorem cayley33_mul_J₃₃_mul_conjTranspose [StarRing R] [Invertible (2 : R)]
    {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    cayley33 ζ₀ * J₃₃ R * (cayley33 ζ₀)ᴴ = blockDiag42 (ζ₃₁ ζ₀) (-ζ₀) := by
  have h1 : cayley33 ζ₀ * J₃₃ R * (cayley33 ζ₀)ᴴ =
      (fromBlocks (J₁₁ R) 0 0 (blockDiag22 ζ₀ (-ζ₀))).submatrix
        embedEquiv6.symm embedEquiv6.symm := by
    simp [cayley33, embed22Mat, J₃₃_eq_perm_fromBlocks, conjTranspose_submatrix,
      fromBlocks_conjTranspose, submatrix_mul_equiv, fromBlocks_multiply,
      cayley22_mul_J₂₂_mul_conjTranspose hζ]
  rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [J₁₁, blockDiag22, blockDiag42, fin2Sum2, fin4Sum2, embedEquiv6, fin2Sum4, perm6,
      finSumFinEquiv, Fin.addCases, ζ₃₁_apply]
/-- Similitude fiber product $\mathrm{GU}(\zeta_{3,1}(\zeta_0)) \times_{\mathbb{G}_m}
\mathrm{GU}(\zeta_0)$. -/
noncomputable def similitudeFiberSubgroup [StarRing R] (ζ₀ : GL (Fin 2) R) :
    Subgroup (GU (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R)) × GU (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :=
  have : HasFaithfulSMulForm (ζ₀ : Matrix (Fin 2) (Fin 2) R) :=
    HasFaithfulSMulForm.of_isUnit ζ₀.isUnit
  ((similitude (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))).comp (MonoidHom.fst _ _)).eqLocus
    ((similitude (ζ₀ : Matrix (Fin 2) (Fin 2) R)).comp (MonoidHom.snd _ _))
theorem mem_similitudeFiberSubgroup_iff [StarRing R] (ζ₀ : GL (Fin 2) R)
    {p : GU (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R)) × GU (ζ₀ : Matrix (Fin 2) (Fin 2) R)} :
    p ∈ similitudeFiberSubgroup ζ₀ ↔
      @similitude _ _ _ _ _ _ (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R)) _ p.1 =
        @similitude _ _ _ _ _ _ (ζ₀ : Matrix (Fin 2) (Fin 2) R)
          (HasFaithfulSMulForm.of_isUnit ζ₀.isUnit) p.2 := Iff.rfl
/-- Lift $(g_1, g_2) \in \mathrm{U}(\zeta_{3,1}) \times \mathrm{U}(\zeta_0)$ to fiber product. -/
def mkSimilitudeFiberOfU [StarRing R] (ζ₀ : GL (Fin 2) R)
    (g₁ : U (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))) (g₂ : U (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    similitudeFiberSubgroup ζ₀ := ⟨(⟨g₁.1, U_le_GU _ g₁.2⟩, ⟨g₂.1, U_le_GU _ g₂.2⟩),
  ((similitude_eq_iff _ 1).mpr (by rw [Units.val_one, one_smul]; exact mem_U_iff.mp g₁.2)).trans
    ((@similitude_eq_iff _ _ _ _ _ _ ζ₀.val (HasFaithfulSMulForm.of_isUnit ζ₀.isUnit)
      ⟨g₂.1, U_le_GU _ g₂.2⟩ 1).mpr
      (by rw [Units.val_one, one_smul]; exact mem_U_iff.mp g₂.2)).symm⟩
@[simp] theorem mkSimilitudeFiberOfU_coe [StarRing R] (ζ₀ : GL (Fin 2) R)
    (g₁ : U (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))) (g₂ : U (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    (mkSimilitudeFiberOfU ζ₀ g₁ g₂).1 = (⟨g₁.1, U_le_GU _ g₁.2⟩, ⟨g₂.1, U_le_GU _ g₂.2⟩) := by
  rw [mkSimilitudeFiberOfU]
private lemma doublingEmbed_similitude_aux [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : similitudeFiberSubgroup ζ₀) :
    IsUnitarySimilitude (J₃₃ R) (((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val *
      blockDiag42 p.1.1.1.val p.1.2.1.val * cayley33 ζ₀.val)
      (similitude (ζ₃₁ ζ₀.val) p.1.1 : R) := by
  let _ : HasFaithfulSMulForm ζ₀.val := HasFaithfulSMulForm.of_isUnit ζ₀.isUnit
  set μ := similitude (ζ₃₁ ζ₀.val) p.1.1
  have hp1 : p.1.1.1.val * ζ₃₁ ζ₀.val * p.1.1.1.valᴴ = (μ : R) • ζ₃₁ ζ₀.val :=
    mul_form_mul_conjTranspose p.1.1
  have hp2 : p.1.2.1.val * ζ₀.val * p.1.2.1.valᴴ = (μ : R) • ζ₀.val := by
    rw [← show similitude ζ₀.val p.1.2 = μ from p.2.symm]; exact mul_form_mul_conjTranspose p.1.2
  have hsm : (μ : R) • blockDiag42 (ζ₃₁ ζ₀.val) (-ζ₀.val) =
      blockDiag42 ((μ : R) • ζ₃₁ ζ₀.val) ((μ : R) • -ζ₀.val) := by
    simp only [blockDiag42, ← submatrix_smul_apply, fromBlocks_smul, smul_zero]
  refine conj_inv_isUnitarySimilitude (cayley33_mul_J₃₃_mul_conjTranspose hζ) ?_
  rw [isUnitarySimilitude_iff, hsm]
  change blockDiag42 p.1.1.1.val p.1.2.1.val * blockDiag42 (ζ₃₁ ζ₀.val) (-ζ₀.val) *
    (blockDiag42 p.1.1.1.val p.1.2.1.val)ᴴ = _
  simp only [blockDiag42, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
    submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, hp1, hp2, smul_neg]
/-- **Garrett doubling embedding** $\imath : \mathrm{GU}(\zeta_{3,1}(\zeta_0)) \times_{\mathbb{G}_m}
\mathrm{GU}(\zeta_0) \hookrightarrow \mathrm{GU}(J_{3,3})$. -/
noncomputable def doublingEmbed [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    similitudeFiberSubgroup ζ₀ →* GU (J₃₃ R) where
  toFun p := ⟨(cayley33GL ζ₀)⁻¹ * blockDiagEquiv fin4Sum2 p.1.1.1 p.1.2.1 * cayley33GL ζ₀,
    ⟨similitude (ζ₃₁ ζ₀.val) p.1.1, star_similitude p.1.1, doublingEmbed_similitude_aux ζ₀ hζ p⟩⟩
  map_one' := Subtype.ext <| by
    have h1 : blockDiagEquiv fin4Sum2 (1 : GL (Fin 4) R) (1 : GL (Fin 2) R) = 1 :=
      Units.ext (by simp [blockDiagEquiv, fromBlocks_one])
    change (cayley33GL ζ₀)⁻¹ * blockDiagEquiv fin4Sum2 1 1 * cayley33GL ζ₀ = 1
    rw [h1, mul_one, inv_mul_cancel]
  map_mul' p q := Subtype.ext <| by
    change (cayley33GL ζ₀)⁻¹ * blockDiagEquiv fin4Sum2 (p.1.1.1 * q.1.1.1) (p.1.2.1 * q.1.2.1) *
      cayley33GL ζ₀ = _
    simp only [Subgroup.coe_mul, blockDiagEquiv_mul, mul_assoc, mul_inv_cancel_left]
@[simp] theorem doublingEmbed_coe [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : similitudeFiberSubgroup ζ₀) : ((doublingEmbed ζ₀ hζ p).1 : Matrix (Fin 6) (Fin 6) R) =
      ((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val * blockDiag42 p.1.1.1.val p.1.2.1.val *
        cayley33 ζ₀.val := (rfl)
@[simp] theorem similitude_doublingEmbed [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : similitudeFiberSubgroup ζ₀) : similitude (J₃₃ R) (doublingEmbed ζ₀ hζ p) =
      similitude (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R)) p.1.1 :=
  (similitude_eq_iff _ _).mpr (doublingEmbed_similitude_aux ζ₀ hζ p)
/-- `doublingEmbed` is injective. -/
theorem doublingEmbed_injective [StarRing R] [Invertible (2 : R)] (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    Function.Injective (doublingEmbed ζ₀ hζ) := fun _ _ hpq ↦
  let ⟨h1, h2⟩ := blockDiagEquiv_inj fin4Sum2 (cayley33GL ζ₀) (congrArg Subtype.val hpq)
  Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
/-! ### Klingen and Siegel Parabolic Subgroups -/
/-- Block upper-triangular Klingen condition on $M \in M_4(R)$ for block sizes $(1, 2, 1)$. -/
def IsKlingenMatrix (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0
@[simp] theorem isKlingenMatrix_iff {M : Matrix (Fin 4) (Fin 4) R} :
    IsKlingenMatrix M ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := Iff.rfl
/-- Klingen parabolic subgroup $P_{\mathrm{GU}(3,1)} \le \mathrm{GU}(\zeta_{3,1}(\zeta_0))$. -/
def klingenParabolic [StarRing R] (ζ₀ : GL (Fin 2) R) :
    Subgroup (GU (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))) where
  carrier := {g | IsKlingenMatrix (g.1 : Matrix (Fin 4) (Fin 4) R)}
  one_mem' := by simp [IsKlingenMatrix]
  mul_mem' := by rintro a b ⟨hA10, hA20, hA30, hA31, hA32⟩ ⟨hB10, hB20, hB30, hB31, hB32⟩; (
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_four,
      hA10, hA20, hA30, hA31, hA32, hB10, hB20, hB30, hB31, hB32])
  inv_mem' {g} hg := by
    set Z := (fromBlocks (-J₁₁ R) 0 0 (ζ₀⁻¹ : GL (Fin 2) R).val).submatrix
      embedEquiv4.symm embedEquiv4.symm
    have hZ_left : ζ₃₁ ζ₀.val * Z = 1 := by
      have hJ : J₁₁ R * (-J₁₁ R) = 1 := by
        rw [J₁₁_eq_fromBlocks, ← submatrix_neg_apply, submatrix_mul_equiv, Matrix.mul_neg,
          splitJ_mul_self 1, neg_neg, submatrix_one_equiv]
      simp [ζ₃₁, Z, submatrix_mul_equiv, fromBlocks_multiply, hJ, fromBlocks_one]
    set μ := similitude (ζ₃₁ ζ₀.val) g; set X := (((μ⁻¹ : Rˣ) : R)) • (ζ₃₁ ζ₀.val * g.1.valᴴ * Z)
    have hmul : g.1.val * X = 1 := by
      simp only [X, Matrix.mul_smul, ← Matrix.mul_assoc]
      rw [mul_form_mul_conjTranspose, Matrix.smul_mul, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul, hZ_left]
    have hinv : g⁻¹.1.val = X := by
      simpa [Matrix.mul_assoc, Subgroup.coe_inv] using (congrArg (g⁻¹.1.val * ·) hmul).symm
    change IsKlingenMatrix g⁻¹.1.val; rw [hinv]; rcases hg with ⟨h10, h20, h30, h31, h32⟩
    have ⟨z00, z01, z02, z10, z20, z31, z32⟩ : Z 0 0 = 0 ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 0 = 0 ∧
        Z 2 0 = 0 ∧ Z 3 1 = 0 ∧ Z 3 2 = 0 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Z, J₁₁, embedEquiv4, fin2Sum2, perm4, finSumFinEquiv, Fin.addCases]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four,
      conjTranspose_apply, ζ₃₁_apply, h10, h20, h30, h31, h32, z00, z01, z02, z10, z20, z31, z32]
@[simp] theorem mem_klingenParabolic_iff [StarRing R] {ζ₀ : GL (Fin 2) R}
    {g : GU (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))} :
    g ∈ klingenParabolic ζ₀ ↔ IsKlingenMatrix g.1.val := Iff.rfl
/-- Siegel parabolic condition on $M \in M_6(R)$ (zero lower-left $3 \times 3$ block). -/
def IsSiegelMatrix (M : Matrix (Fin 6) (Fin 6) R) : Prop :=
  (M.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
    (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)).toBlocks₂₁ = 0
theorem isSiegelMatrix_def (M : Matrix (Fin 6) (Fin 6) R) :
    IsSiegelMatrix M ↔ (M.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
      (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)).toBlocks₂₁ = 0 := Iff.rfl
private lemma J₃₃_submatrix_fin3Sum3 : (J₃₃ R).submatrix fin3Sum3 fin3Sum3 =
    fromBlocks (0 : Matrix (Fin 3) (Fin 3) R) 1 (-1) 0 := by simp [J₃₃]
end ConcreteFormsAndDoubling
/-- The standard Siegel parabolic subgroup $Q_{\mathrm{GU}(3,3)} \le \mathrm{GU}(J_{3,3})$. -/
def siegelParabolic (R : Type*) [CommRing R] [StarRing R] : Subgroup (GU (J₃₃ R)) where
  carrier := {g | IsSiegelMatrix (g.1 : Matrix (Fin 6) (Fin 6) R)}
  one_mem' := by
    change ((1 : Matrix (Fin 6) (Fin 6) R).submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0
    rw [show (1 : Matrix (Fin 6) (Fin 6) R).submatrix fin3Sum3 fin3Sum3 = 1 by simp]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  mul_mem' {a b} ha hb := by
    change (a.1.val.submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0 at ha
    change (b.1.val.submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0 at hb
    change ((a.1.val * b.1.val).submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0
    rw [← submatrix_mul_equiv _ _ fin3Sum3 fin3Sum3 fin3Sum3, ← fromBlocks_toBlocks
      (a.1.val.submatrix _ _), ← fromBlocks_toBlocks (b.1.val.submatrix _ _), ha, hb,
      fromBlocks_multiply]; simp [toBlocks_fromBlocks₂₁]
  inv_mem' {g} hg := by
    change (g.1.val.submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0 at hg
    change (g⁻¹.1.val.submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0
    rw [inv_val_eq_of_mul_self_eq_neg_one J₃₃_mul_self g]
    have hsm : ∀ c : R, (c • (J₃₃ R * g.1.valᴴ * J₃₃ R)).submatrix fin3Sum3 fin3Sum3 =
        c • ((J₃₃ R).submatrix fin3Sum3 fin3Sum3 * (g.1.val.submatrix fin3Sum3 fin3Sum3)ᴴ *
          (J₃₃ R).submatrix fin3Sum3 fin3Sum3) := fun c ↦ by
      rw [submatrix_smul_apply, ← submatrix_mul_equiv _ (J₃₃ R) fin3Sum3 fin3Sum3 fin3Sum3,
        ← submatrix_mul_equiv (J₃₃ R) g.1.valᴴ fin3Sum3 fin3Sum3 fin3Sum3, conjTranspose_submatrix]
    rw [hsm, J₃₃_submatrix_fin3Sum3, ← fromBlocks_toBlocks (g.1.val.submatrix fin3Sum3 fin3Sum3),
      hg, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, fromBlocks_multiply]
    simp [fromBlocks_smul, fromBlocks_neg]
section SiegelBlocks
variable {R : Type*} [CommRing R] [StarRing R]
@[simp] theorem mem_siegelParabolic_iff {g : GU (J₃₃ R)} :
    g ∈ siegelParabolic R ↔ IsSiegelMatrix g.1.val := Iff.rfl
/-- **Block characterization of the Siegel parabolic subgroup** $Q_{\mathrm{GU}(3,3)}$. -/
theorem siegelParabolic_blocks {g : GU (J₃₃ R)} (hg : g ∈ siegelParabolic R) :
    let M := (g.1 : Matrix (Fin 6) (Fin 6) R).submatrix
      (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
    M.toBlocks₁₁ * M.toBlocks₂₂ᴴ = (similitude (J₃₃ R) g : R) • 1 ∧
      M.toBlocks₁₁ * M.toBlocks₁₂ᴴ = M.toBlocks₁₂ * M.toBlocks₁₁ᴴ := by
  intro M; have hC : M.toBlocks₂₁ = 0 := hg
  have heq := congrArg (fun X : Matrix (Fin 6) (Fin 6) R ↦ X.submatrix fin3Sum3 fin3Sum3)
    (mul_form_mul_conjTranspose g)
  have hlhs : (g.1.val * J₃₃ R * g.1.valᴴ).submatrix fin3Sum3 fin3Sum3 =
      M * (J₃₃ R).submatrix fin3Sum3 fin3Sum3 * Mᴴ := by
    change _ = g.1.val.submatrix fin3Sum3 fin3Sum3 * _ * (g.1.val.submatrix fin3Sum3 fin3Sum3)ᴴ
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  have hrhs : ((similitude (J₃₃ R) g : R) • J₃₃ R).submatrix fin3Sum3 fin3Sum3 =
      fromBlocks 0 ((similitude (J₃₃ R) g : R) • 1) (-((similitude (J₃₃ R) g : R) • 1)) 0 := by
    rw [submatrix_smul_apply, J₃₃_submatrix_fin3Sum3, fromBlocks_smul, smul_zero, smul_neg]
  rw [hlhs, hrhs, J₃₃_submatrix_fin3Sum3, ← fromBlocks_toBlocks M, hC,
    fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, fromBlocks_multiply] at heq
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, fromBlocks_inj] at heq
  exact ⟨heq.2.1, sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact heq.1)⟩
end SiegelBlocks
/-! ### Skew-Hermitian Heisenberg Groups, Jacobi Groups, and Doubling Compatibility -/
/-- The skew-Hermitian Heisenberg group $H(J)$ attached to $J \in M_m(R)$ over a `StarRing`. -/
structure SkewHeisenberg {m} (R : Type*) [AddGroup R] [StarAddMonoid R] (J : Matrix m m R) where
  /-- Row vector $v \in M_{1, m}(R)$. -/
  vec : Matrix (Fin 1) m R
  /-- Self-adjoint (`star`-fixed) central coordinate $\sigma \in R$. -/
  center : selfAdjoint R
namespace SkewHeisenberg
@[ext] theorem ext {m R} [AddGroup R] [StarAddMonoid R] {J : Matrix m m R}
    {a b : SkewHeisenberg R J} (hv : a.vec = b.vec) (hc : (a.center : R) = (b.center : R)) :
    a = b := by cases a; cases b; congr; exact Subtype.ext hc
private lemma star_quad_of_skew {m} [Fintype m] {R} [CommRing R] [StarRing R] {J : Matrix m m R}
    (hJ : Jᴴ = -J) (v₁ v₂ : Matrix (Fin 1) m R) :
    star ((v₁ * J * v₂ᴴ) 0 0) = -((v₂ * J * v₁ᴴ) 0 0) := by
  have hm : (v₁ * J * v₂ᴴ)ᴴ = -(v₂ * J * v₁ᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ,
      ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  simpa [conjTranspose_apply] using congrFun (congrFun hm 0) 0
section Group
variable {m : Type*} [Fintype m] {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)]
  {J : Matrix m m R}
/-- Star-fixed cocycle $\frac{1}{2}(v_1 J v_2^{\mathrm{H}} + \overline{v_1 J v_2^{\mathrm{H}}})$. -/
def cocycle (J : Matrix m m R) (v₁ v₂ : Matrix (Fin 1) m R) : selfAdjoint R :=
  ⟨⅟(2 : R) * ((v₁ * J * v₂ᴴ) 0 0 + star ((v₁ * J * v₂ᴴ) 0 0)), by
    rw [selfAdjoint.mem_iff, star_mul, star_invOf_two, star_add, star_star, add_comm, mul_comm]⟩
@[simp] theorem coe_cocycle (J : Matrix m m R) (v₁ v₂ : Matrix (Fin 1) m R) :
    (cocycle J v₁ v₂ : R) = ⅟(2 : R) * ((v₁ * J * v₂ᴴ) 0 0 + star ((v₁ * J * v₂ᴴ) 0 0)) := (rfl)
/-- Group structure on `SkewHeisenberg R J` with central extension cocycle `cocycle J`. -/
instance instGroup (J : Matrix m m R) : Group (SkewHeisenberg R J) where
  one := ⟨0, 0⟩; mul a b := ⟨a.vec + b.vec, a.center + b.center + cocycle J a.vec b.vec⟩
  inv a := ⟨-a.vec, -a.center + cocycle J a.vec a.vec⟩
  mul_assoc a b c := ext (add_assoc _ _ _) <| by
    change (a.center : R) + b.center + cocycle J a.vec b.vec + c.center +
        cocycle J (a.vec + b.vec) c.vec = (a.center : R) +
      (b.center + c.center + cocycle J b.vec c.vec) + cocycle J a.vec (b.vec + c.vec)
    simp only [coe_cocycle, Matrix.add_mul, conjTranspose_add, Matrix.mul_add, Matrix.add_apply,
      star_add]; ring
  one_mul a := ext (zero_add a.vec) (by
    change (0 : R) + a.center + cocycle J 0 a.vec = a.center; simp [cocycle])
  mul_one a := ext (add_zero a.vec) (by
    change (a.center : R) + 0 + cocycle J a.vec 0 = a.center; simp [cocycle])
  inv_mul_cancel a := ext (neg_add_cancel a.vec) (by
    change -(a.center : R) + cocycle J a.vec a.vec + a.center + cocycle J (-a.vec) a.vec = 0
    simp only [coe_cocycle, Matrix.neg_mul, Matrix.neg_apply, star_neg]; ring)
@[simp] theorem one_vec : (1 : SkewHeisenberg R J).vec = 0 := (rfl)
@[simp] theorem one_center : ((1 : SkewHeisenberg R J).center : R) = 0 := (rfl)
@[simp] theorem mul_vec (a b : SkewHeisenberg R J) : (a * b).vec = a.vec + b.vec := (rfl)
@[simp] theorem mul_center (a b : SkewHeisenberg R J) :
    ((a * b).center : R) = (a.center : R) + (b.center : R) + (cocycle J a.vec b.vec : R) := (rfl)
@[simp] theorem inv_vec (a : SkewHeisenberg R J) : a⁻¹.vec = -a.vec := (rfl)
/-- When $J^{\mathrm{H}} = -J$, the inverse in `SkewHeisenberg R J` negates both coordinates. -/
theorem inv_center_of_skew (hJ : Jᴴ = -J) (a : SkewHeisenberg R J) :
    (a⁻¹.center : R) = -(a.center : R) := by
  change -(a.center : R) + (cocycle J a.vec a.vec : R) = -(a.center : R)
  rw [coe_cocycle, star_quad_of_skew hJ a.vec a.vec, add_neg_cancel, mul_zero, add_zero]
end Group
end SkewHeisenberg
/-- Semidirect-product Jacobi group $H(J) \rtimes \mathrm{U}(J)$ with right row-vector action. -/
structure SkewJacobi {m : Type*} [Fintype m] [DecidableEq m] (R : Type*) [CommRing R] [StarRing R]
    (J : Matrix m m R) where
  /-- Heisenberg unipotent component $h \in H(J)$. -/
  heis : SkewHeisenberg R J
  /-- Unitary Levi component $g \in \mathrm{U}(J)$. -/
  levi : U J
namespace SkewJacobi
@[ext] theorem ext {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R] [StarRing R]
    {J : Matrix m m R} {a b : SkewJacobi R J} (hh : a.heis = b.heis) (hl : a.levi = b.levi) :
    a = b := by cases a; cases b; congr
section Group
variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R] [StarRing R]
  [Invertible (2 : R)] {J : Matrix m m R}
/-- Right unitary action on `SkewHeisenberg R J`: $(v, \sigma) \mapsto (v g, \sigma)$. -/
def actHeis (g : U J) (h : SkewHeisenberg R J) : SkewHeisenberg R J := ⟨h.vec * g.1.val, h.center⟩
private lemma actHeis_mul (g : U J) (a b : SkewHeisenberg R J) :
    actHeis g (a * b) = actHeis g a * actHeis g b := by
  have hmid : (a.vec * g.1.val) * J * (b.vec * g.1.val)ᴴ = a.vec * J * b.vecᴴ := by
    calc (a.vec * g.1.val) * J * (b.vec * g.1.val)ᴴ
        = a.vec * (g.1.val * J * g.1.valᴴ) * b.vecᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = a.vec * J * b.vecᴴ := by rw [mem_U_iff.mp g.2]
  refine SkewHeisenberg.ext (Matrix.add_mul a.vec b.vec g.1.val) ?_
  change (a.center : R) + b.center + SkewHeisenberg.cocycle J a.vec b.vec =
    (a.center : R) + b.center + SkewHeisenberg.cocycle J (a.vec * g.1.val) (b.vec * g.1.val)
  simp only [SkewHeisenberg.coe_cocycle, hmid]
/-- Semidirect-product group structure on `SkewJacobi R J` matching $u(h) m(g)$ multiplication. -/
instance instGroup (J : Matrix m m R) : Group (SkewJacobi R J) where
  one := ⟨1, 1⟩; mul a b := ⟨a.heis * actHeis a.levi⁻¹ b.heis, a.levi * b.levi⟩
  inv a := ⟨actHeis a.levi a.heis⁻¹, a.levi⁻¹⟩
  mul_assoc a b c := by
    have hact : ∀ (g₁ g₂ : U J) (h : SkewHeisenberg R J),
        actHeis (g₁ * g₂) h = actHeis g₂ (actHeis g₁ h) :=
      fun _ _ _ ↦ SkewHeisenberg.ext (by simp [actHeis, Matrix.mul_assoc]) rfl
    refine ext ?_ (mul_assoc a.levi b.levi c.levi)
    change a.heis * actHeis a.levi⁻¹ b.heis * actHeis (a.levi * b.levi)⁻¹ c.heis =
      a.heis * actHeis a.levi⁻¹ (b.heis * actHeis b.levi⁻¹ c.heis)
    rw [actHeis_mul, _root_.mul_inv_rev, hact, mul_assoc]
  one_mul a := ext (by
    change 1 * actHeis (1 : U J)⁻¹ a.heis = a.heis
    rw [inv_one, show actHeis (1 : U J) a.heis = a.heis from
      SkewHeisenberg.ext (by simp [actHeis]) rfl, one_mul]) (one_mul a.levi)
  mul_one a := ext (by
    change a.heis * actHeis a.levi⁻¹ 1 = a.heis
    rw [show actHeis a.levi⁻¹ 1 = 1 from SkewHeisenberg.ext (by simp [actHeis]) rfl, mul_one])
    (mul_one a.levi)
  inv_mul_cancel a := ext (by
    change actHeis a.levi a.heis⁻¹ * actHeis (a.levi⁻¹)⁻¹ a.heis = 1
    rw [inv_inv, ← actHeis_mul, inv_mul_cancel]; exact SkewHeisenberg.ext (by simp [actHeis]) rfl)
    (inv_mul_cancel a.levi)
@[simp] theorem one_heis : (1 : SkewJacobi R J).heis = 1 := (rfl)
@[simp] theorem one_levi : (1 : SkewJacobi R J).levi = 1 := (rfl)
@[simp] theorem mul_heis (a b : SkewJacobi R J) : (a * b).heis = a.heis * actHeis a.levi⁻¹ b.heis :=
  (rfl)
@[simp] theorem mul_levi (a b : SkewJacobi R J) : (a * b).levi = a.levi * b.levi := (rfl)
end Group
end SkewJacobi
private def scalar11 {S : Type*} (c : S) : Matrix (Fin 1) (Fin 1) S := Matrix.of fun _ _ ↦ c
private lemma scalar11_add {S : Type*} [Add S] (a b : S) :
    scalar11 (a + b) = scalar11 a + scalar11 b := by ext i j; simp [scalar11]
section JacobiEmbeddings
variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)]
private def heisTop2 {m : Type*} [Fintype m] (J : Matrix m m R)
    (h : SkewHeisenberg R J) : Matrix (Fin 2) (Fin 2) R :=
  (fromBlocks (1 : Matrix (Fin 1) (Fin 1) R)
    (scalar11 ((h.center : R) + ⅟(2 : R) * (h.vec * J * h.vecᴴ) 0 0)) 0 1).submatrix
      fin1Sum1.symm fin1Sum1.symm
private def heisTopR {m : Type*} (v : Matrix (Fin 1) m R) : Matrix (Fin 2) m R :=
  (fromBlocks v 0 (0 : Matrix (Fin 1) m R) 0).submatrix
    fin1Sum1.symm (Equiv.sumEmpty m (Fin 0)).symm
private def heisBotL {m : Type*} [Fintype m] (J : Matrix m m R)
    (v : Matrix (Fin 1) m R) : Matrix m (Fin 2) R :=
  (fromBlocks (0 : Matrix m (Fin 1) R) (J * vᴴ) (0 : Matrix (Fin 0) (Fin 1) R) 0).submatrix
    (Equiv.sumEmpty m (Fin 0)).symm fin1Sum1.symm
private def heisBlock {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m R)
    (h : SkewHeisenberg R J) : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) R :=
  fromBlocks (heisTop2 J h) (heisTopR h.vec) (heisBotL J h.vec) 1
private lemma heisBlock_one {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m R) :
    heisBlock J (1 : SkewHeisenberg R J) = 1 := by
  have hs0 : scalar11 (0 : R) = 0 := by ext i j; rfl
  rw [heisBlock, SkewHeisenberg.one_vec,
    show heisTop2 J 1 = 1 by simp [heisTop2, hs0, fromBlocks_one],
    show heisTopR (0 : Matrix (Fin 1) m R) = 0 by simp [heisTopR],
    show heisBotL J (0 : Matrix (Fin 1) m R) = 0 by simp [heisBotL], fromBlocks_one]
private lemma heisBlock_mul {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m R}
    (hJ : Jᴴ = -J) (a b : SkewHeisenberg R J) :
    heisBlock J a * heisBlock J b = heisBlock J (a * b) := by
  have hba := SkewHeisenberg.star_quad_of_skew hJ a.vec b.vec
  have hmid : heisTopR a.vec * heisBotL J b.vec =
      (fromBlocks 0 (scalar11 ((a.vec * J * b.vecᴴ) 0 0)) 0 0).submatrix
        fin1Sum1.symm fin1Sum1.symm := by
    have h11 : a.vec * (J * b.vecᴴ) = scalar11 ((a.vec * J * b.vecᴴ) 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp [scalar11, Matrix.mul_assoc]
    simp [heisTopR, heisBotL, submatrix_mul_equiv, fromBlocks_multiply, h11]
  have htop : heisTop2 J a * heisTop2 J b + heisTopR a.vec * heisBotL J b.vec =
      heisTop2 J (a * b) := by
    have hvv : ((a.vec + b.vec) * J * (a.vec + b.vec)ᴴ) 0 0 = (a.vec * J * a.vecᴴ) 0 0 +
        (a.vec * J * b.vecᴴ) 0 0 + (b.vec * J * a.vecᴴ) 0 0 + (b.vec * J * b.vecᴴ) 0 0 := by
      simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]; ring
    have hsc : ((b.center : R) + ⅟(2 : R) * (b.vec * J * b.vecᴴ) 0 0 +
          ((a.center : R) + ⅟(2 : R) * (a.vec * J * a.vecᴴ) 0 0)) + (a.vec * J * b.vecᴴ) 0 0 =
        ((a * b).center : R) + ⅟(2 : R) * ((a * b).vec * J * (a * b).vecᴴ) 0 0 := by
      rw [SkewHeisenberg.mul_center, SkewHeisenberg.coe_cocycle, SkewHeisenberg.mul_vec, hvv, hba]
      linear_combination -((a.vec * J * b.vecᴴ) 0 0) * (invOf_two_add_invOf_two (R := R))
    rw [hmid, heisTop2, heisTop2, heisTop2, submatrix_mul_equiv, fromBlocks_multiply,
      submatrix_add_apply, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      ← scalar11_add, hsc]
  have htr : heisTop2 J a * heisTopR b.vec + heisTopR a.vec = heisTopR (a.vec + b.vec) := by
    rw [heisTop2, heisTopR, heisTopR, heisTopR, submatrix_mul_equiv, fromBlocks_multiply,
      submatrix_add_apply, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, add_comm b.vec a.vec]
  have hbl : heisBotL J a.vec * heisTop2 J b + heisBotL J b.vec = heisBotL J (a.vec + b.vec) := by
    rw [heisTop2, heisBotL, heisBotL, heisBotL, submatrix_mul_equiv, fromBlocks_multiply,
      submatrix_add_apply, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
      conjTranspose_add, Matrix.mul_add]
  have hbr : heisBotL J a.vec * heisTopR b.vec + (1 : Matrix m m R) = 1 := by
    rw [show heisBotL J a.vec * heisTopR b.vec = 0 by
      simp [heisBotL, heisTopR, submatrix_mul_equiv, fromBlocks_multiply], zero_add]
  simp [heisBlock, fromBlocks_multiply, htop, htr, hbl, hbr]
private lemma heisBlock_unitary {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m R}
    (hJ : Jᴴ = -J) (h : SkewHeisenberg R J) :
    heisBlock J h * fromBlocks (J₁₁ R) 0 0 J * (heisBlock J h)ᴴ = fromBlocks (J₁₁ R) 0 0 J := by
  have hskew := SkewHeisenberg.star_quad_of_skew hJ h.vec h.vec
  have htrJ : heisTopR h.vec * J = (fromBlocks (h.vec * J) 0 (0 : Matrix (Fin 1) m R) 0).submatrix
      fin1Sum1.symm (Equiv.sumEmpty m (Fin 0)).symm := by
    ext i j; cases i using fin1Sum1.surjective.forall.mpr with
    | _ s => cases s <;> simp [heisTopR, Matrix.mul_apply]
  have h11 : heisTop2 J h * J₁₁ R * (heisTop2 J h)ᴴ +
      heisTopR h.vec * J * (heisTopR h.vec)ᴴ = J₁₁ R := by
    have htrH : heisTopR h.vec * J * (heisTopR h.vec)ᴴ =
        (fromBlocks (scalar11 ((h.vec * J * h.vecᴴ) 0 0)) 0 0 0).submatrix
          fin1Sum1.symm fin1Sum1.symm := by
      have hvJv : h.vec * J * h.vecᴴ = scalar11 ((h.vec * J * h.vecᴴ) 0 0) := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [htrJ, heisTopR, conjTranspose_submatrix, fromBlocks_conjTranspose, submatrix_mul_equiv,
        fromBlocks_multiply]
      simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]; congr 1; congr 1
    have hscH : (scalar11 ((h.center : R) + ⅟(2 : R) * (h.vec * J * h.vecᴴ) 0 0))ᴴ =
        scalar11 ((h.center : R) - ⅟(2 : R) * (h.vec * J * h.vecᴴ) 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp only [conjTranspose_apply, scalar11, Matrix.of_apply,
        star_add, selfAdjoint.star_val_eq, star_mul, star_invOf_two, hskew]; ring
    have hcan : -scalar11 ((h.center : R) + ⅟(2 : R) * (h.vec * J * h.vecᴴ) 0 0) +
        scalar11 ((h.center : R) - ⅟(2 : R) * (h.vec * J * h.vecᴴ) 0 0) +
        scalar11 ((h.vec * J * h.vecᴴ) 0 0) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp only [Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, scalar11, Matrix.of_apply]
      linear_combination -((h.vec * J * h.vecᴴ) 0 0) * (invOf_two_add_invOf_two (R := R))
    rw [htrH, J₁₁_eq_fromBlocks, heisTop2, conjTranspose_submatrix, fromBlocks_conjTranspose, hscH,
      submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply,
      submatrix_add_apply, fromBlocks_add]
    simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add, hcan]
  have h12 : heisTop2 J h * J₁₁ R * (heisBotL J h.vec)ᴴ + heisTopR h.vec * J = 0 := by
    have hHJ : (J * h.vecᴴ)ᴴ = -(h.vec * J) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hJ, Matrix.mul_neg]
    rw [htrJ, J₁₁_eq_fromBlocks, heisTop2, heisBotL, conjTranspose_submatrix,
      fromBlocks_conjTranspose, hHJ, submatrix_mul_equiv, submatrix_mul_equiv,
      fromBlocks_multiply, fromBlocks_multiply, submatrix_add_apply, fromBlocks_add]
    simp [neg_add_cancel]
  have h21 : heisBotL J h.vec * J₁₁ R * (heisTop2 J h)ᴴ + J * (heisTopR h.vec)ᴴ = 0 := by
    have h12H := congrArg conjTranspose h12; have hJ11H : (J₁₁ R)ᴴ = -J₁₁ R := by
      rw [J₁₁_eq_fromBlocks, conjTranspose_submatrix, splitJ_conjTranspose 1, submatrix_neg_apply]
    rw [conjTranspose_zero, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_mul, hJ, hJ11H] at h12H
    have hneg := congrArg Neg.neg h12H
    simp only [neg_add_rev, neg_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hneg
    rwa [← Matrix.mul_assoc, add_comm] at hneg
  have h22 : heisBotL J h.vec * J₁₁ R * (heisBotL J h.vec)ᴴ + J = J := by
    rw [show heisBotL J h.vec * J₁₁ R * (heisBotL J h.vec)ᴴ = 0 by
      rw [J₁₁_eq_fromBlocks, heisBotL, conjTranspose_submatrix, fromBlocks_conjTranspose,
        submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply]; simp,
      zero_add]
  simp [heisBlock, fromBlocks_conjTranspose, fromBlocks_multiply, h11, h12, h21, h22]
private lemma heisBlock_mul_levi {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m R}
    (g : U J) (h : SkewHeisenberg R J) :
    heisBlock J (SkewJacobi.actHeis g⁻¹ h) * fromBlocks 1 0 0 g.1.val =
      fromBlocks 1 0 0 g.1.val * heisBlock J h := by
  set w := SkewJacobi.actHeis g⁻¹ h
  have hwg : w.vec * g.1.val = h.vec := by
    change h.vec * (g⁻¹ : U J).1.val * g.1.val = h.vec
    rw [Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.mul_one]
  have htr : heisTopR w.vec * g.1.val = heisTopR h.vec := by
    rw [← hwg]; ext i j; cases i using fin1Sum1.surjective.forall.mpr with
    | _ s => cases s <;> simp [heisTopR, Matrix.mul_apply]
  have hbl : g.1.val * heisBotL J h.vec = heisBotL J w.vec := by
    have hJ : g.1.val * (J * h.vecᴴ) = J * w.vecᴴ := by
      rw [← hwg, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mem_U_iff.mp g.2]
    ext i j; cases j using fin1Sum1.surjective.forall.mpr with
    | _ s => cases s <;> simp [heisBotL, Matrix.mul_apply, ← hJ]
  have ht2 : heisTop2 J w = heisTop2 J h := by
    have hmat : w.vec * J * w.vecᴴ = h.vec * J * h.vecᴴ :=
      (congrArg (fun M ↦ w.vec * M * w.vecᴴ) (mem_U_iff.mp g.2).symm).trans
        (by simp only [← hwg, conjTranspose_mul, Matrix.mul_assoc])
    simp only [heisTop2, show w.center = h.center from rfl, hmat]
  simp [heisBlock, fromBlocks_multiply, htr, hbl, ht2]
private def heisBorderToU {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (e : Fin 2 ⊕ m ≃ c) {J : Matrix m m R} (hJ : Jᴴ = -J) :
    SkewHeisenberg R J →* U ((fromBlocks (J₁₁ R) 0 0 J).submatrix e.symm e.symm) where
  toFun h := ⟨⟨(heisBlock J h).submatrix e.symm e.symm, (heisBlock J h⁻¹).submatrix e.symm e.symm,
      by rw [submatrix_mul_equiv, heisBlock_mul hJ, mul_inv_cancel, heisBlock_one]; simp,
      by rw [submatrix_mul_equiv, heisBlock_mul hJ, inv_mul_cancel, heisBlock_one]; simp⟩,
    by rw [mem_U_iff]; change (heisBlock J h).submatrix _ _ * _ * _ = _
       rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, heisBlock_unitary hJ]⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change (heisBlock J 1).submatrix _ _ = 1; rw [heisBlock_one, submatrix_one_equiv]
  map_mul' a b := Subtype.ext <| Units.ext <| by
    change (heisBlock J (a * b)).submatrix _ _ = _ * _; rw [submatrix_mul_equiv, heisBlock_mul hJ]
private def borderLeviToU {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (e : Fin 2 ⊕ m ≃ c) (J : Matrix m m R) :
    U J →* U ((fromBlocks (J₁₁ R) 0 0 J).submatrix e.symm e.symm) where
  toFun g := ⟨blockDiagEquiv e 1 g.1, by
    rw [mem_U_iff]; change (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 g.1.val).submatrix _ _ *
      _ * ((fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 g.1.val).submatrix _ _)ᴴ = _
    simp [conjTranspose_submatrix, fromBlocks_conjTranspose, submatrix_mul_equiv,
      fromBlocks_multiply, mem_U_iff.mp g.2]⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (1 : Matrix m m R)).submatrix _ _ = 1
    rw [fromBlocks_one, submatrix_one_equiv]
  map_mul' a b := Subtype.ext <| by simpa using blockDiagEquiv_mul e (1 : GL (Fin 2) R) 1 a.1 b.1
private def jacobiBorderToU {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    (e : Fin 2 ⊕ m ≃ c) {J : Matrix m m R} (hJ : Jᴴ = -J) :
    SkewJacobi R J →* U ((fromBlocks (J₁₁ R) 0 0 J).submatrix e.symm e.symm) where
  toFun p := heisBorderToU e hJ p.heis * borderLeviToU e J p.levi; map_one' := by simp
  map_mul' a b := Subtype.ext <| Units.ext <| by
    have hlb : fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (a.levi.1.val * b.levi.1.val) =
        fromBlocks 1 0 0 a.levi.1.val * fromBlocks 1 0 0 b.levi.1.val := by
      simp [fromBlocks_multiply]
    change (heisBlock J (a.heis * SkewJacobi.actHeis a.levi⁻¹ b.heis)).submatrix e.symm e.symm *
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (a.levi.1.val * b.levi.1.val)).submatrix
        e.symm e.symm = ((heisBlock J a.heis).submatrix e.symm e.symm * (fromBlocks
      (1 : Matrix (Fin 2) (Fin 2) R) 0 0 a.levi.1.val).submatrix e.symm e.symm) * ((heisBlock J
      b.heis).submatrix e.symm e.symm * (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0
      b.levi.1.val).submatrix e.symm e.symm)
    simp only [← heisBlock_mul hJ, hlb, submatrix_mul_equiv]; congr 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ (fromBlocks _ _ _ a.levi.1.val),
      heisBlock_mul_levi, Matrix.mul_assoc]
/-- Heisenberg matrix embedding $u_{3,1} : H(\zeta_0) \hookrightarrow \mathrm{U}(\zeta_{3,1})$. -/
def heisenbergToU31 {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    SkewHeisenberg R ζ₀ →* U (ζ₃₁ ζ₀) := heisBorderToU embedEquiv4 hζ
/-- `heisenbergToU31` is injective. -/
theorem heisenbergToU31_injective {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    Function.Injective (heisenbergToU31 hζ) := fun a b h ↦ by
  have hval : (heisBlock ζ₀ a).submatrix embedEquiv4.symm embedEquiv4.symm =
      (heisBlock ζ₀ b).submatrix embedEquiv4.symm embedEquiv4.symm :=
    congrArg (fun z : U (ζ₃₁ ζ₀) ↦ z.1.val) h
  have hblk : heisBlock ζ₀ a = heisBlock ζ₀ b :=
    Matrix.ext fun x y ↦ by simpa using congrFun (congrFun hval (embedEquiv4 x)) (embedEquiv4 y)
  have hfb := fromBlocks_inj.mp hblk
  have hv : a.vec = b.vec := by
    ext i j; fin_cases i
    simpa [heisTopR, fin1Sum1, finSumFinEquiv, Fin.addCases] using congrFun (congrFun hfb.2.1 0) j
  have h01 := congrFun (congrFun hfb.1 0) 1
  simp only [heisTop2, hv, fin1Sum1, finSumFinEquiv, Fin.addCases, submatrix_apply] at h01
  exact SkewHeisenberg.ext hv (by simpa [scalar11] using h01)
/-- Levi embedding $m_{3,1} : \mathrm{U}(\zeta_0) \hookrightarrow \mathrm{U}(\zeta_{3,1})$. -/
def leviToU31 (ζ₀ : Matrix (Fin 2) (Fin 2) R) : U ζ₀ →* U (ζ₃₁ ζ₀) := borderLeviToU embedEquiv4 ζ₀
omit [Invertible (2 : R)] in
@[simp] theorem leviToU31_coe_0_0 (ζ₀ : Matrix (Fin 2) (Fin 2) R) (g : U ζ₀) :
    ((leviToU31 ζ₀ g).1 : Matrix (Fin 4) (Fin 4) R) 0 0 = 1 := by
  rw [leviToU31, borderLeviToU]; change (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 g.1.val)
    (embedEquiv4.symm 0) (embedEquiv4.symm 0) = 1
  rw [show embedEquiv4.symm 0 = Sum.inl 0 from rfl]; simp
omit [Invertible (2 : R)] in
@[simp] theorem leviToU31_coe_3_3 (ζ₀ : Matrix (Fin 2) (Fin 2) R) (g : U ζ₀) :
    ((leviToU31 ζ₀ g).1 : Matrix (Fin 4) (Fin 4) R) 3 3 = 1 := by
  rw [leviToU31, borderLeviToU]; change (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 g.1.val)
    (embedEquiv4.symm 3) (embedEquiv4.symm 3) = 1
  rw [show embedEquiv4.symm 3 = Sum.inl 1 from rfl]; simp
/-- Jacobi matrix embedding $H(\zeta_0) \rtimes \mathrm{U}(\zeta_0) \hookrightarrow
\mathrm{U}(\zeta_{3,1}(\zeta_0))$. -/
def jacobiToU31 {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    SkewJacobi R ζ₀ →* U (ζ₃₁ ζ₀) := jacobiBorderToU embedEquiv4 hζ
@[simp] theorem jacobiToU31_eq_mul {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (p : SkewJacobi R ζ₀) : jacobiToU31 hζ p = heisenbergToU31 hζ p.heis * leviToU31 ζ₀ p.levi := by
  rw [jacobiToU31, jacobiBorderToU, heisenbergToU31, leviToU31]; rfl
/-- Every element in the image of `jacobiToU31` lies in the Klingen parabolic subgroup. -/
theorem jacobiToU31_mem_klingenParabolic (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : SkewJacobi R (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    (⟨(jacobiToU31 hζ p).1, U_le_GU _ (jacobiToU31 hζ p).2⟩ :
      GU (ζ₃₁ (ζ₀ : Matrix (Fin 2) (Fin 2) R))) ∈ klingenParabolic ζ₀ := by
  rw [mem_klingenParabolic_iff]
  change IsKlingenMatrix (((heisBlock _ p.heis).submatrix embedEquiv4.symm embedEquiv4.symm) *
    ((fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 p.levi.1.val).submatrix
      embedEquiv4.symm embedEquiv4.symm)); rw [submatrix_mul_equiv, heisBlock, fromBlocks_multiply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [heisTop2, heisTopR, heisBotL, fin1Sum1, embedEquiv4,
    fin2Sum2, perm4, finSumFinEquiv, Fin.addCases, Matrix.mul_apply]
private def ucongr {n : Type*} [Fintype n] [DecidableEq n] {J₁ J₂ : Matrix n n R} (h : J₁ = J₂) :
    U J₁ ≃* U J₂ where
  toFun g := ⟨g.1, h ▸ g.2⟩; invFun g := ⟨g.1, h.symm ▸ g.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
/-- Heisenberg matrix embedding $u_{3,3} : H(J_{2,2}) \hookrightarrow \mathrm{U}(J_{3,3})$. -/
def heisenbergToU33 : SkewHeisenberg R (J₂₂ R) →* U (J₃₃ R) :=
  (ucongr J₃₃_eq_perm_fromBlocks.symm).toMonoidHom.comp
    (heisBorderToU embedEquiv6 conjTranspose_J₂₂)
/-- Every element in the image of `heisenbergToU33` lies in the Siegel parabolic subgroup. -/
theorem heisenbergToU33_mem_siegelParabolic (h : SkewHeisenberg R (J₂₂ R)) :
    (⟨(heisenbergToU33 h).1, U_le_GU _ (heisenbergToU33 h).2⟩ : GU (J₃₃ R)) ∈
      siegelParabolic R := by
  rw [mem_siegelParabolic_iff, isSiegelMatrix_def]
  change (((heisBlock (J₂₂ R) h).submatrix embedEquiv6.symm embedEquiv6.symm).submatrix
    fin3Sum3 fin3Sum3).toBlocks₂₁ = 0
  ext i j; fin_cases i <;> fin_cases j <;> simp [toBlocks₂₁, heisBlock, heisTop2, heisTopR,
    heisBotL, fin1Sum1, embedEquiv6, fin2Sum4, fin3Sum3, perm6, finSumFinEquiv, Fin.addCases]
/-- Jacobi matrix embedding $H(J_{2,2}) \rtimes \mathrm{U}(J_{2,2}) \to \mathrm{U}(J_{3,3})$. -/
def jacobiToU33 : SkewJacobi R (J₂₂ R) →* U (J₃₃ R) :=
  (ucongr J₃₃_eq_perm_fromBlocks.symm).toMonoidHom.comp
    (jacobiBorderToU embedEquiv6 conjTranspose_J₂₂)
@[simp] theorem jacobiToU33_eq_mul (p : SkewJacobi R (J₂₂ R)) :
    jacobiToU33 p = heisenbergToU33 p.heis * embed22To33 p.levi := by
  apply Subtype.ext; apply Units.ext; dsimp [jacobiToU33, heisenbergToU33, embed22To33, ucongr,
    jacobiBorderToU, heisBorderToU, borderLeviToU]; rfl
private def rowPair (x y : Matrix (Fin 1) (Fin 2) R) : Matrix (Fin 1) (Fin 4) R :=
  (fromBlocks x y (0 : Matrix (Fin 0) (Fin 2) R) 0).submatrix
    (Equiv.sumEmpty (Fin 1) (Fin 0)).symm fin2Sum2.symm
omit [Invertible (2 : R)] in
private lemma rowPair_mul_J₂₂_mul_conjTranspose (x₁ y₁ x₂ y₂ : Matrix (Fin 1) (Fin 2) R) :
    (rowPair x₁ y₁ * J₂₂ R * (rowPair x₂ y₂)ᴴ) 0 0 = (x₁ * y₂ᴴ - y₁ * x₂ᴴ) 0 0 := by
  have hM : rowPair x₁ y₁ * J₂₂ R * (rowPair x₂ y₂)ᴴ = (fromBlocks (x₁ * y₂ᴴ - y₁ * x₂ᴴ) 0 0
      0).submatrix (Equiv.sumEmpty (Fin 1) (Fin 0)).symm (Equiv.sumEmpty (Fin 1) (Fin 0)).symm := by
    simp only [rowPair, J₂₂, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
      submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, sub_eq_add_neg, add_comm]
  rw [hM]; rfl
private lemma neg_half_mul_conjTranspose {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (y : Matrix (Fin 1) (Fin 2) R) : (-((⅟(2 : R)) • (y * ζ₀)))ᴴ = (⅟(2 : R)) • (ζ₀ * yᴴ) := by
  rw [conjTranspose_neg, conjTranspose_smul, star_invOf_two, conjTranspose_mul, hζ,
    Matrix.neg_mul, smul_neg, neg_neg]
private lemma rowPair_zeta_quad {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (x y : Matrix (Fin 1) (Fin 2) R) : (rowPair x (-((⅟(2 : R)) • (x * ζ₀))) * J₂₂ R *
      (rowPair y (-((⅟(2 : R)) • (y * ζ₀))))ᴴ) 0 0 = (x * ζ₀ * yᴴ) 0 0 := by
  rw [rowPair_mul_J₂₂_mul_conjTranspose, neg_half_mul_conjTranspose hζ y, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.smul_mul, sub_neg_eq_add, Matrix.mul_assoc, ← add_smul,
    invOf_two_add_invOf_two, one_smul]
/-- Doubling Heisenberg map $H(\zeta_0) \to H(J_{2,2})$, $x \mapsto (x, -\frac{1}{2}x\zeta_0)$. -/
def heisenbergDoublingMap {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀) :
    SkewHeisenberg R ζ₀ →* SkewHeisenberg R (J₂₂ R) where
  toFun h := ⟨rowPair h.vec (-((⅟(2 : R)) • (h.vec * ζ₀))), h.center⟩
  map_one' := SkewHeisenberg.ext (by ext i j; fin_cases i; fin_cases j <;>
    simp [rowPair, fin2Sum2, finSumFinEquiv, Fin.addCases]) rfl
  map_mul' a b := SkewHeisenberg.ext (by ext i j; fin_cases i; fin_cases j <;>
      simp [rowPair, fin2Sum2, finSumFinEquiv, Fin.addCases, Matrix.add_mul, smul_add] <;> ring) <|
    by change ((a.center : R) + b.center + SkewHeisenberg.cocycle ζ₀ a.vec b.vec) =
         (a.center : R) + b.center + SkewHeisenberg.cocycle (J₂₂ R) _ _
       simp only [SkewHeisenberg.coe_cocycle, rowPair_zeta_quad hζ]
@[simp] theorem heisenbergDoublingMap_center {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (h : SkewHeisenberg R ζ₀) : (heisenbergDoublingMap hζ h).center = h.center := by
  rw [heisenbergDoublingMap]; rfl
theorem heisenbergDoublingMap_vec_quad {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (h : SkewHeisenberg R ζ₀) :
    ((heisenbergDoublingMap hζ h).vec * J₂₂ R * (heisenbergDoublingMap hζ h).vecᴴ) 0 0 =
      (h.vec * ζ₀ * h.vecᴴ) 0 0 := rowPair_zeta_quad hζ h.vec h.vec
private lemma doublingEmbed_heis_comm {ζ₀ : Matrix (Fin 2) (Fin 2) R} (hζ : ζ₀ᴴ = -ζ₀)
    (h : SkewHeisenberg R ζ₀) : blockDiag42 ((heisenbergToU31 hζ h).1.val) 1 * cayley33 ζ₀ =
      cayley33 ζ₀ * (heisenbergToU33 (heisenbergDoublingMap hζ h)).1.val := by
  set hd := heisenbergDoublingMap hζ h
  have hc : hd.center = h.center := heisenbergDoublingMap_center hζ h
  have hq : (hd.vec * J₂₂ R * hd.vecᴴ) 0 0 = (h.vec * ζ₀ * h.vecᴴ) 0 0 :=
    heisenbergDoublingMap_vec_quad hζ h
  have ht2_eq : heisTop2 (J₂₂ R) hd = heisTop2 ζ₀ h := by simp only [heisTop2, hc, hq]
  have hr0H : blockDiag22 ζ₀ 0 * (rowPair h.vec 0)ᴴ = (fromBlocks (ζ₀ * h.vecᴴ) 0 0 0).submatrix
      fin2Sum2.symm (Equiv.sumEmpty (Fin 1) (Fin 0)).symm := by
    rw [blockDiag22, rowPair, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
      submatrix_mul_equiv, fromBlocks_multiply]; simp
  have hbd_eq : blockDiag42 ((heisenbergToU31 hζ h).1.val) 1 = (fromBlocks (heisTop2 ζ₀ h)
      (heisTopR (rowPair h.vec 0)) (heisBotL (blockDiag22 ζ₀ 0) (rowPair h.vec 0)) 1).submatrix
      embedEquiv6.symm embedEquiv6.symm := by
    have hheis_val : (heisenbergToU31 hζ h).1.val =
        (heisBlock ζ₀ h).submatrix embedEquiv4.symm embedEquiv4.symm := rfl
    have hbot0 : heisBotL (blockDiag22 ζ₀ 0) (rowPair h.vec 0) = (fromBlocks (0 : Matrix (Fin 4)
        (Fin 1) R) ((fromBlocks (ζ₀ * h.vecᴴ) 0 0 0).submatrix fin2Sum2.symm
        (Equiv.sumEmpty (Fin 1) (Fin 0)).symm) (0 : Matrix (Fin 0) (Fin 1) R) 0).submatrix
        (Equiv.sumEmpty (Fin 4) (Fin 0)).symm fin1Sum1.symm := by simp only [heisBotL, hr0H]
    rw [hheis_val, hbot0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockDiag42, heisBlock, heisTopR, heisBotL, rowPair, fin1Sum1, fin4Sum2, embedEquiv4,
        embedEquiv6, fin2Sum2, fin2Sum4, perm4, perm6, finSumFinEquiv, Fin.addCases]
  have hrc : rowPair h.vec 0 * cayley22 ζ₀ = hd.vec := by
    change _ = rowPair h.vec (-((⅟(2 : R)) • (h.vec * ζ₀)))
    simp [rowPair, cayley22, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_smul]
  have htr_eq : heisTopR (rowPair h.vec 0) * cayley22 ζ₀ = heisTopR hd.vec := by
    rw [← hrc]; ext i j; cases i using fin1Sum1.surjective.forall.mpr with
    | _ s => cases s <;> simp [heisTopR, Matrix.mul_apply]
  have hcol : cayley22 ζ₀ * (J₂₂ R * hd.vecᴴ) = blockDiag22 ζ₀ 0 * (rowPair h.vec 0)ᴴ := by
    have h1 : hd.vecᴴ = (fromBlocks h.vecᴴ 0 ((⅟(2 : R)) • (ζ₀ * h.vecᴴ)) 0).submatrix
        fin2Sum2.symm (Equiv.sumEmpty (Fin 1) (Fin 0)).symm := by
      change (rowPair h.vec (-((⅟(2 : R)) • (h.vec * ζ₀))))ᴴ = _
      rw [rowPair, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
        neg_half_mul_conjTranspose hζ h.vec]
    rw [h1, hr0H, J₂₂, cayley22, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.smul_mul, neg_neg, ← add_smul, invOf_two_add_invOf_two, one_smul,
      neg_add_cancel]
  have hbl_eq : cayley22 ζ₀ * heisBotL (J₂₂ R) hd.vec =
      heisBotL (blockDiag22 ζ₀ 0) (rowPair h.vec 0) := by
    ext k j; cases j using fin1Sum1.surjective.forall.mpr with
    | _ s => cases s <;> simp [heisBotL, Matrix.mul_apply, ← hcol]
  rw [hbd_eq]; change (fromBlocks (heisTop2 ζ₀ h) (heisTopR (rowPair h.vec 0)) (heisBotL
    (blockDiag22 ζ₀ 0) (rowPair h.vec 0)) 1).submatrix _ _ * (fromBlocks 1 0 0
    (cayley22 ζ₀)).submatrix _ _ = (fromBlocks 1 0 0 (cayley22 ζ₀)).submatrix _ _ *
    (heisBlock (J₂₂ R) hd).submatrix _ _
  rw [heisBlock, ht2_eq, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    htr_eq, hbl_eq]
/-- **Jacobi–Doubling Compatibility Theorem**: under Garrett's doubling embedding $\imath$,
$\imath(u_{3,1}(x, \sigma)\, m_{3,1}(g_1),\, g_2) = u_{3,3}(x, -\frac{1}{2}x\zeta_0, \sigma) \cdot
\jmath(\imath_0(g_1, g_2))$. -/
theorem doublingEmbed_jacobi (ζ₀ : GL (Fin 2) R)
    (hζ : (ζ₀ : Matrix (Fin 2) (Fin 2) R)ᴴ = -(ζ₀ : Matrix (Fin 2) (Fin 2) R))
    (p : SkewJacobi R (ζ₀ : Matrix (Fin 2) (Fin 2) R)) (g₂ : U (ζ₀ : Matrix (Fin 2) (Fin 2) R)) :
    ((doublingEmbed ζ₀ hζ (mkSimilitudeFiberOfU ζ₀ (jacobiToU31 hζ p) g₂)).1 :
        Matrix (Fin 6) (Fin 6) R) =
      ((jacobiToU33 ⟨heisenbergDoublingMap hζ p.heis, doublingEmbed22 ζ₀ hζ (p.levi, g₂)⟩).1 :
        Matrix (Fin 6) (Fin 6) R) := by
  set H := (heisenbergToU31 hζ p.heis).1.val; set L := (leviToU31 ζ₀.val p.levi).1.val
  have hlevi : blockDiag42 L g₂.1.val = embed22Mat (blockDiag22 p.levi.1.val g₂.1.val) := by
    have hlval : L = (fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 p.levi.1.val).submatrix
        embedEquiv4.symm embedEquiv4.symm := rfl
    rw [hlval]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag42, embed22Mat,
      blockDiag22, fin4Sum2, embedEquiv4, embedEquiv6, fin2Sum2, fin2Sum4, perm4, perm6,
      finSumFinEquiv, Fin.addCases]
  have hSinv_heis : ((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val * blockDiag42 H 1 * cayley33 ζ₀.val =
      (heisenbergToU33 (heisenbergDoublingMap hζ p.heis)).1.val := by
    rw [Matrix.mul_assoc, doublingEmbed_heis_comm hζ p.heis, ← Matrix.mul_assoc,
      ← coe_cayley33GL, Units.inv_mul, Matrix.one_mul]
  have hSinv_levi : ((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val * blockDiag42 L g₂.1.val *
      cayley33 ζ₀.val = (embed22To33 (doublingEmbed22 ζ₀ hζ (p.levi, g₂))).1.val := by
    rw [hlevi]; simp only [cayley33GL, cayley33, blockDiagEquiv, embed22To33_coe,
      doublingEmbed22_coe, embed22Mat]
    change (fromBlocks 1 0 0 ((cayley22GL ζ₀)⁻¹ : GL (Fin 4) R).val).submatrix _ _ *
      (fromBlocks 1 0 0 (blockDiag22 p.levi.1.val g₂.1.val)).submatrix _ _ *
      (fromBlocks 1 0 0 (cayley22 ζ₀.val)).submatrix _ _ = _
    simp [submatrix_mul_equiv, fromBlocks_multiply]
  rw [doublingEmbed_coe]; have hsplit : blockDiag42 ((jacobiToU31 hζ p).1.val) g₂.1.val =
      blockDiag42 H 1 * blockDiag42 L g₂.1.val := by
    change blockDiag42 (H * L) g₂.1.val = _; simp [blockDiag42, submatrix_mul_equiv,
      fromBlocks_multiply]
  change ((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val * blockDiag42 ((jacobiToU31 hζ p).1.val) g₂.1.val *
    cayley33 ζ₀.val = (heisenbergToU33 (heisenbergDoublingMap hζ p.heis)).1.val *
    (embed22To33 (doublingEmbed22 ζ₀ hζ (p.levi, g₂))).1.val
  rw [hsplit, ← hSinv_heis, ← hSinv_levi, show ((cayley33GL ζ₀)⁻¹ : GL (Fin 6) R).val *
    (blockDiag42 H 1 * blockDiag42 L g₂.1.val) * cayley33 ζ₀.val = (((cayley33GL ζ₀)⁻¹ :
    GL (Fin 6) R).val * blockDiag42 H 1 * cayley33 ζ₀.val) * (((cayley33GL ζ₀)⁻¹ :
    GL (Fin 6) R).val * blockDiag42 L g₂.1.val * cayley33 ζ₀.val) by simp only [Matrix.mul_assoc,
    ← coe_cayley33GL, Units.mul_inv_cancel_left]]
end JacobiEmbeddings
/-! ### Nontriviality and Non-Vacuity Witnesses -/
section Witnesses
/-- Standard skew-Hermitian $2 \times 2$ matrix $i I_2 \in \mathrm{GL}_2(\mathbb{C})$. -/
def stdSkew2 : GL (Fin 2) ℂ :=
  ⟨Complex.I • 1, (-Complex.I) • 1, by simp [smul_smul], by simp [smul_smul]⟩
@[simp] theorem coe_stdSkew2 : (stdSkew2 : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • 1 := by
  rw [stdSkew2]
/-- Non-vacuity witness for `GU (ζ₃₁ stdSkew2)` over $\mathbb{C}$. -/
theorem exists_mem_and_notMem_GU_zeta31_complex :
    (∃ g : GU (ζ₃₁ (stdSkew2 : Matrix (Fin 2) (Fin 2) ℂ)),
      similitude (ζ₃₁ (stdSkew2 : Matrix (Fin 2) (Fin 2) ℂ)) g ≠ 1) ∧
    (∃ g : GL (Fin 4) ℂ, g ∉ GU (ζ₃₁ (stdSkew2 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  constructor
  · set g0 : GL (Fin 4) ℂ := ⟨(2 : ℂ) • 1, (2⁻¹ : ℂ) • 1,
      by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num,
      by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num⟩
    set u4 : ℂˣ := ⟨4, 4⁻¹, by norm_num, by norm_num⟩
    have hsim4 : g0.val * ζ₃₁ stdSkew2.val * g0.valᴴ = (u4 : ℂ) • ζ₃₁ stdSkew2.val := by
      change ((2 : ℂ) • 1) * ζ₃₁ stdSkew2.val * ((2 : ℂ) • 1)ᴴ = (4 : ℂ) • ζ₃₁ stdSkew2.val
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]; norm_num
    let gGU : GU (ζ₃₁ stdSkew2.val) := ⟨g0, ⟨u4, by change star (4 : ℂ) = 4; norm_num, hsim4⟩⟩
    refine ⟨gGU, ?_⟩; rw [(similitude_eq_iff gGU u4).mpr hsim4]
    intro h; have hv : (4 : ℂ) = 1 := congrArg Units.val h; norm_num at hv
  · refine ⟨⟨diagonal ![2, 1, 1, 1], diagonal ![2⁻¹, 1, 1, 1], by ext i j; fin_cases i <;>
      fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, fun ⟨μ, _, hμ⟩ ↦ ?_⟩
    have h03 : (2 : ℂ) = (μ : ℂ) := by
      simpa [ζ₃₁_apply, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hμ 0) 3
    have h11 : Complex.I = (μ : ℂ) * Complex.I := by
      simpa [stdSkew2, ζ₃₁_apply, Matrix.mul_apply, Fin.sum_univ_four] using
        congrFun (congrFun hμ 1) 1
    rw [← h03] at h11; exact Complex.I_ne_zero (by linear_combination -h11)
/-- Non-vacuity witness for `U (J₃₃ ℂ)` and `siegelParabolic ℂ`. -/
theorem exists_nontrivial_U_J33_and_siegelParabolic_complex :
    (∃ g : U (J₃₃ ℂ), g ≠ 1 ∧ (⟨g.1, U_le_GU _ g.2⟩ : GU (J₃₃ ℂ)) ∈ siegelParabolic ℂ) ∧
    (∃ g : GU (J₃₃ ℂ), g ∉ siegelParabolic ℂ) := by
  constructor
  · let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
    set h : SkewHeisenberg ℂ (J₂₂ ℂ) := ⟨0, ⟨1, by simp [selfAdjoint.mem_iff]⟩⟩
    have hval : ((heisenbergToU33 h).1 : Matrix (Fin 6) (Fin 6) ℂ) =
        (heisBlock (J₂₂ ℂ) h).submatrix embedEquiv6.symm embedEquiv6.symm := rfl
    refine ⟨heisenbergToU33 h, fun heq ↦ ?_, heisenbergToU33_mem_siegelParabolic h⟩
    have h03 := congrFun (congrFun (congrArg (fun x : U (J₃₃ ℂ) ↦ x.1.val) heq) 0) 3
    rw [hval] at h03; simp [h, heisBlock, heisTop2, scalar11, fin1Sum1, embedEquiv6, fin2Sum4,
      perm6, finSumFinEquiv, Fin.addCases] at h03
  · set jGL : GL (Fin 6) ℂ := ⟨J₃₃ ℂ, -J₃₃ ℂ, by rw [Matrix.mul_neg, J₃₃_mul_self, neg_neg],
      by rw [Matrix.neg_mul, J₃₃_mul_self, neg_neg]⟩
    have hjU : jGL ∈ U (J₃₃ ℂ) := by rw [mem_U_iff]; change J₃₃ ℂ * J₃₃ ℂ * (J₃₃ ℂ)ᴴ = _; simp
    refine ⟨⟨jGL, U_le_GU _ hjU⟩, fun hs ↦ ?_⟩
    have hsub : ((J₃₃ ℂ).submatrix fin3Sum3 fin3Sum3).toBlocks₂₁ = 0 := hs
    rw [J₃₃_submatrix_fin3Sum3] at hsub; simpa [toBlocks_fromBlocks₂₁] using
      congrFun (congrFun hsub 0) 0
/-- Non-commutativity witness for `SkewHeisenberg ℂ stdSkew2`. -/
theorem exists_noncommuting_skewHeisenberg_complex :
    let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
    ∃ a b : SkewHeisenberg ℂ (stdSkew2 : Matrix (Fin 2) (Fin 2) ℂ), a * b ≠ b * a := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  set va : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  set vb : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then Complex.I else 0
  refine ⟨⟨va, 0⟩, ⟨vb, 0⟩, fun hab ↦ ?_⟩
  have hc : (SkewHeisenberg.cocycle stdSkew2.val va vb : ℂ) = (SkewHeisenberg.cocycle stdSkew2.val
    vb va : ℂ) := by simpa using congrArg (fun x ↦ (x.center : ℂ)) hab
  have hab1 : (va * stdSkew2.val * vbᴴ) 0 0 = 1 ∧ (vb * stdSkew2.val * vaᴴ) 0 0 = -1 := by
    constructor <;> simp [va, vb, stdSkew2, Matrix.mul_apply, conjTranspose_apply]
  rw [SkewHeisenberg.coe_cocycle, SkewHeisenberg.coe_cocycle, hab1.1, hab1.2] at hc;
    norm_num [invOf_eq_inv] at hc
end Witnesses
end UnitarySimilitude
