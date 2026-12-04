module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Prod

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Bloch-Kato Cohomology, Tamagawa Purity, and GMA Extension Control Away from p

Algebraic and cohomological theory of away-from-`p` Frobenius-inertia representations, unramified
Bloch-Kato finite cohomology `H¹_f(E_v, V)`, Tamagawa determinant purity, the inflation-restriction
short exact sequence, contragredient Tate-twist duality `H⁰(E_v, V*(1))`, pure local cohomological
vanishing, and automatic `H¹_f` membership for block GMA extensions across finite places `v ∤ p`,
with closed non-scalar ground realizations over `ℚ`, `ZMod 7`, and `ZMod 5` and four sharpness
counterexamples.

## References

* J. Bellaiche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Asterisque 324, Soc. Math. France, Section 6.8 and Section 8.2 (Proposition 8.2.5).
* S. Bloch and K. Kato (1990), *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. 86, Birkhauser, 333-400, Section 3.
* R. Jannsen (1988), *Continuous etale cohomology*, Math. Ann. 280, 207-245.
-/

@[expose] public noncomputable section

namespace NumberTheory.GaloisDeformation.InertiaTrivExt1f

/-! ### 1. Local Frobenius-inertia modules, Bloch-Kato `H¹_f`, and Tamagawa purity -/

/-- A local away-from-`p` Frobenius-inertia module over `R` on an `R`-module `V`. -/
structure InertiaFrobModule (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  /-- The residue norm scalar `q_v ∈ R` at the finite place `v ∤ p`. -/
  qv : R
  /-- The Frobenius `R`-linear endomorphism `φ_v : V →ₗ[R] V`. -/
  frob : V →ₗ[R] V
  /-- The tame inertia / nilpotent monodromy `R`-linear endomorphism `N_v : V →ₗ[R] V`. -/
  inertiaOp : V →ₗ[R] V

section InertiaFrobBasic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The tame Galois commutation law `φ_v(N_v(v)) = q_v • N_v(φ_v(v))` for all `v ∈ V`. -/
def IsTameInertiaFrob (M : InertiaFrobModule R V) : Prop :=
  ∀ v : V, M.frob (M.inertiaOp v) = M.qv • M.inertiaOp (M.frob v)

/-- Definitional characterization of `IsTameInertiaFrob`. -/
theorem isTameInertiaFrob_iff (M : InertiaFrobModule R V) :
    IsTameInertiaFrob M ↔ ∀ v : V, M.frob (M.inertiaOp v) = M.qv • M.inertiaOp (M.frob v) :=
  Iff.rfl

/-- Any module with `N_v = 0` satisfies the tame Frobenius-inertia commutation relation. -/
theorem isTameInertiaFrob_of_inertiaOp_eq_zero (M : InertiaFrobModule R V)
    (hN : M.inertiaOp = 0) : IsTameInertiaFrob M := fun v ↦ by simp [hN]

/-- The shifted Frobenius endomorphism `v ↦ φ_v(v) - c • v` on `V` for `c ∈ R`. -/
def inertiaFrobShift (M : InertiaFrobModule R V) (c : R) : V →ₗ[R] V where
  toFun v := M.frob v - c • v
  map_add' x y := by
    rw [map_add, smul_add]
    abel
  map_smul' r x := by rw [RingHom.id_apply, map_smul, smul_comm c r x, smul_sub]
@[scoped simp] theorem inertiaFrobShift_apply (M : InertiaFrobModule R V) (c : R) (v : V) :
    inertiaFrobShift M c v = M.frob v - c • v := rfl
@[scoped simp] theorem inertiaFrobShift_one_apply (M : InertiaFrobModule R V) (v : V) :
    inertiaFrobShift M 1 v = M.frob v - v := by rw [inertiaFrobShift_apply, one_smul]

/-- Intertwining identity `(φ_v - q_v • 1)(N_v x) = q_v • N_v((φ_v - 1) x)` when `M` is tame. -/
theorem inertiaFrobShift_qv_inertiaOp (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (x : V) :
    inertiaFrobShift M M.qv (M.inertiaOp x) = M.qv • M.inertiaOp (inertiaFrobShift M 1 x) := by
  rw [inertiaFrobShift_apply, inertiaFrobShift_one_apply, hTame x, map_sub, smul_sub]

/-- The inertia-fixed submodule `V^{I_v} = ker(N_v) ≤ V`. -/
def inertiaFixedSubmodule (M : InertiaFrobModule R V) : Submodule R V := LinearMap.ker M.inertiaOp
@[scoped simp] theorem mem_inertiaFixedSubmodule_iff (M : InertiaFrobModule R V) (v : V) :
    v ∈ inertiaFixedSubmodule M ↔ M.inertiaOp v = 0 := Iff.rfl

/-- When `M.inertiaOp = 0`, the inertia-fixed submodule `V^{I_v}` is `⊤`. -/
theorem inertiaFixedSubmodule_eq_top_of_zero (M : InertiaFrobModule R V)
    (hN : M.inertiaOp = 0) : inertiaFixedSubmodule M = ⊤ := by
  ext v
  simp [hN]

/-- The degree-zero local Galois invariant submodule `H⁰(E_v, V) = ker(φ_v - 1) ⊓ V^{I_v}`. -/
def localH0Submodule (M : InertiaFrobModule R V) : Submodule R V :=
  LinearMap.ker (inertiaFrobShift M 1) ⊓ inertiaFixedSubmodule M
@[scoped simp] theorem mem_localH0Submodule_iff (M : InertiaFrobModule R V) (v : V) :
    v ∈ localH0Submodule M ↔ M.frob v = v ∧ M.inertiaOp v = 0 := by
  rw [localH0Submodule, Submodule.mem_inf, LinearMap.mem_ker, inertiaFrobShift_one_apply,
    sub_eq_zero, mem_inertiaFixedSubmodule_iff]

/-- If `ker(φ_v - 1) = ⊥` on `V`, then `H⁰(E_v, V) = ⊥`. -/
theorem localH0Submodule_eq_bot_of_ker_eq_bot (M : InertiaFrobModule R V)
    (hker : LinearMap.ker (inertiaFrobShift M 1) = ⊥) : localH0Submodule M = ⊥ := by
  rw [localH0Submodule, hker, bot_inf_eq]

/-- When `IsUnit M.qv` and `M` is tame, `φ_v` preserves `V^{I_v}`. -/
theorem frob_mem_inertiaFixed_of_isUnit (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) {v : V}
    (hv : v ∈ inertiaFixedSubmodule M) : M.frob v ∈ inertiaFixedSubmodule M := by
  rw [mem_inertiaFixedSubmodule_iff] at hv ⊢
  obtain ⟨u, hu⟩ := hqv
  have hrel : (u : R) • M.inertiaOp (M.frob v) = 0 := by rw [hu, ← hTame v, hv, map_zero]
  simpa [smul_smul] using congrArg (fun y : V ↦ (↑u⁻¹ : R) • y) hrel

/-- Restriction of `φ_v - 1` to `V^{I_v}` when `M` is tame and `IsUnit M.qv`. -/
def inertiaFixedFrobSubOne (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (hqv : IsUnit M.qv) : inertiaFixedSubmodule M →ₗ[R] inertiaFixedSubmodule M where
  toFun x := ⟨inertiaFrobShift M 1 x.1, by
    rw [inertiaFrobShift_one_apply]
    exact Submodule.sub_mem _ (frob_mem_inertiaFixed_of_isUnit M hTame hqv x.2) x.2⟩
  map_add' x y := Subtype.ext (map_add (inertiaFrobShift M 1) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (inertiaFrobShift M 1) r x.1)
@[scoped simp] theorem coe_inertiaFixedFrobSubOne_apply (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (x : inertiaFixedSubmodule M) :
    ((inertiaFixedFrobSubOne M hTame hqv x : inertiaFixedSubmodule M) : V) = M.frob x.1 - x.1 :=
  inertiaFrobShift_one_apply M x.1

/-- Canonical `R`-linear isomorphism `ker((φ_v - 1)|_{V^{I_v}}) ≃ₗ[R] H⁰(E_v, V)`. -/
def kerInertiaFixedFrobSubOneEquivH0 (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    LinearMap.ker (inertiaFixedFrobSubOne M hTame hqv) ≃ₗ[R] localH0Submodule M where
  toFun z := ⟨z.1.1, by
    rw [mem_localH0Submodule_iff]
    have h0 := congrArg Subtype.val (LinearMap.mem_ker.mp z.2)
    rw [coe_inertiaFixedFrobSubOne_apply, Submodule.coe_zero, sub_eq_zero] at h0
    exact ⟨h0, z.1.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨⟨w.1, ((mem_localH0Submodule_iff M w.1).mp w.2).2⟩, Subtype.ext (by
    rw [coe_inertiaFixedFrobSubOne_apply, Submodule.coe_zero, sub_eq_zero]
    exact ((mem_localH0Submodule_iff M w.1).mp w.2).1)⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[scoped simp] theorem coe_kerInertiaFixedFrobSubOneEquivH0 (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv)
    (z : LinearMap.ker (inertiaFixedFrobSubOne M hTame hqv)) :
    ((kerInertiaFixedFrobSubOneEquivH0 M hTame hqv z : localH0Submodule M) : V) = z.1.1 := rfl

/-- `ker((φ_v - 1)|_{V^{I_v}}) = ⊥` if and only if `localH0Submodule M = ⊥`. -/
theorem ker_inertiaFixedFrobSubOne_eq_bot_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    LinearMap.ker (inertiaFixedFrobSubOne M hTame hqv) = ⊥ ↔ localH0Submodule M = ⊥ := by
  let e := kerInertiaFixedFrobSubOneEquivH0 M hTame hqv
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · let z := e.symm ⟨v, hv⟩
    have hz : z = 0 := Subtype.ext (h z.1 z.2)
    simpa [z] using congrArg (fun w : localH0Submodule M ↦ (w : V)) (congrArg e hz)
  · have hw : e ⟨x, hx⟩ = 0 := Subtype.ext (h _ (e ⟨x, hx⟩).2)
    simpa using congrArg (fun z ↦ z.1) (congrArg e.symm hw)

/-- Bloch-Kato finite (unramified) cohomology `H¹_f(E_v, V) = V^{I_v} / (φ_v - 1)(V^{I_v})`. -/
def blochKatoH1f (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (hqv : IsUnit M.qv) : Type _ :=
  inertiaFixedSubmodule M ⧸ LinearMap.range (inertiaFixedFrobSubOne M hTame hqv)
instance instAddCommGroupBlochKatoH1f (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    AddCommGroup (blochKatoH1f M hTame hqv) := Submodule.Quotient.addCommGroup _
instance instModuleBlochKatoH1f (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Module R (blochKatoH1f M hTame hqv) := Submodule.Quotient.module _

/-- Canonical `R`-linear quotient map `V^{I_v} →ₗ[R] H¹_f(E_v, V)`. -/
def blochKatoH1fMk (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (hqv : IsUnit M.qv) : inertiaFixedSubmodule M →ₗ[R] blochKatoH1f M hTame hqv :=
  Submodule.mkQ (LinearMap.range (inertiaFixedFrobSubOne M hTame hqv))
@[scoped simp] theorem blochKatoH1fMk_eq_zero_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (x : inertiaFixedSubmodule M) :
    blochKatoH1fMk M hTame hqv x = 0 ↔
      ∃ y : inertiaFixedSubmodule M, inertiaFixedFrobSubOne M hTame hqv y = x := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

/-- Surjectivity of `blochKatoH1fMk M hTame hqv`. -/
theorem blochKatoH1fMk_surjective (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Function.Surjective (blochKatoH1fMk M hTame hqv) := Submodule.mkQ_surjective _

/-- `H¹_f(E_v, V)` is subsingleton iff `(φ_v - 1)|_{V^{I_v}}` is surjective. -/
theorem subsingleton_blochKatoH1f_iff_surjective (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Subsingleton (blochKatoH1f M hTame hqv) ↔
      Function.Surjective (inertiaFixedFrobSubOne M hTame hqv) := by
  rw [← LinearMap.range_eq_top]
  refine ⟨fun hsub ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun htop ↦ ⟨fun a b ↦ ?_⟩⟩
  · exact LinearMap.mem_range.mpr
      ((blochKatoH1fMk_eq_zero_iff M hTame hqv x).mp (hsub.elim _ _))
  · obtain ⟨xa, rfl⟩ := blochKatoH1fMk_surjective M hTame hqv a
    obtain ⟨xb, rfl⟩ := blochKatoH1fMk_surjective M hTame hqv b
    have h0 : ∀ u, blochKatoH1fMk M hTame hqv u = 0 := fun u ↦ by
      rw [blochKatoH1fMk_eq_zero_iff, ← LinearMap.mem_range, htop]
      exact Submodule.mem_top
    rw [h0 xa, h0 xb]

/-- Finite Herbrand cardinality balance `|H¹_f(E_v, V)| = |H⁰(E_v, V)|` when `V` is finite. -/
theorem natCard_blochKatoH1f_eq_localH0 [Finite V] (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Nat.card (blochKatoH1f M hTame hqv) = Nat.card (localH0Submodule M) := by
  let f := inertiaFixedFrobSubOne M hTame hqv
  have h1 := AddSubgroup.index_mul_card (LinearMap.range f).toAddSubgroup
  have h2 := AddSubgroup.index_mul_card (LinearMap.ker f).toAddSubgroup
  change Nat.card (blochKatoH1f M hTame hqv) * Nat.card (LinearMap.range f) =
    Nat.card (inertiaFixedSubmodule M) at h1
  change (LinearMap.ker f).toAddSubgroup.index * Nat.card (LinearMap.ker f) =
    Nat.card (inertiaFixedSubmodule M) at h2
  have hquot_ker : (LinearMap.ker f).toAddSubgroup.index = Nat.card (LinearMap.range f) :=
    Nat.card_congr f.quotKerEquivRange.toEquiv
  have hker_card : Nat.card (LinearMap.ker f) = Nat.card (localH0Submodule M) :=
    Nat.card_congr (kerInertiaFixedFrobSubOneEquivH0 M hTame hqv).toEquiv
  rw [hquot_ker, hker_card, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

/-- Integral / modular Tamagawa vanishing on a finite free unramified `R`-module when
`IsUnit (det(φ_v - 1))`. -/
theorem tamagawa_subsingleton_of_isUnit_det [Module.Finite R V] [Module.Free R V]
    (M : InertiaFrobModule R V) (hN : M.inertiaOp = 0) (hqv : IsUnit M.qv)
    (hdet : IsUnit (LinearMap.det (inertiaFrobShift M 1))) :
    localH0Submodule M = ⊥ ∧
      Subsingleton (blochKatoH1f M (isTameInertiaFrob_of_inertiaOp_eq_zero M hN) hqv) := by
  obtain ⟨e, he⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr hdet
  have hleft : (↑e⁻¹ : V →ₗ[R] V) * (↑e : V →ₗ[R] V) = 1 := Units.inv_mul e
  have hright : (↑e : V →ₗ[R] V) * (↑e⁻¹ : V →ₗ[R] V) = 1 := Units.mul_inv e
  rw [he] at hleft hright
  have hinj : Function.Injective (inertiaFrobShift M 1) := fun x y hxy ↦
    (LinearMap.congr_fun hleft x).symm.trans
      ((congrArg (fun z ↦ (↑e⁻¹ : V →ₗ[R] V) z) hxy).trans (LinearMap.congr_fun hleft y))
  refine ⟨localH0Submodule_eq_bot_of_ker_eq_bot M (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
  rw [subsingleton_blochKatoH1f_iff_surjective]
  intro y
  have hx_mem : (↑e⁻¹ : V →ₗ[R] V) y.1 ∈ inertiaFixedSubmodule M := by
    rw [mem_inertiaFixedSubmodule_iff, hN, LinearMap.zero_apply]
  refine ⟨⟨(↑e⁻¹ : V →ₗ[R] V) y.1, hx_mem⟩, Subtype.ext ?_⟩
  rw [coe_inertiaFixedFrobSubOne_apply, ← inertiaFrobShift_one_apply]
  exact LinearMap.congr_fun hright y.1

/-- On a finite free unramified module over a finite ring, `IsUnit (det(φ_v - 1))` forces
`|H¹_f(E_v, V)| = 1`. -/
theorem natCard_blochKatoH1f_eq_one_of_isUnit_det [Module.Finite R V] [Module.Free R V]
    (M : InertiaFrobModule R V) (hN : M.inertiaOp = 0) (hqv : IsUnit M.qv)
    (hdet : IsUnit (LinearMap.det (inertiaFrobShift M 1))) :
    Nat.card (blochKatoH1f M (isTameInertiaFrob_of_inertiaOp_eq_zero M hN) hqv) = 1 := by
  have hsub := (tamagawa_subsingleton_of_isUnit_det M hN hqv hdet).2
  exact @Nat.card_unique (blochKatoH1f M (isTameInertiaFrob_of_inertiaOp_eq_zero M hN) hqv)
    ⟨0⟩ hsub

end InertiaFrobBasic

section InertiaFrobField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

instance instFiniteDimensionalBlochKatoH1f [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    FiniteDimensional K (blochKatoH1f M hTame hqv) :=
  Module.Finite.of_surjective (blochKatoH1fMk M hTame hqv) (blochKatoH1fMk_surjective M hTame hqv)

/-- Bloch-Kato Sec. 3 Herbrand dimension balance `dim_K H¹_f(E_v, V) = dim_K H⁰(E_v, V)`. -/
theorem finrank_blochKatoH1f_eq_localH0 [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Module.finrank K (blochKatoH1f M hTame hqv) = Module.finrank K (localH0Submodule M) := by
  let f := inertiaFixedFrobSubOne M hTame hqv
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hker_eq := LinearEquiv.finrank_eq (kerInertiaFixedFrobSubOneEquivH0 M hTame hqv)
  change Module.finrank K (blochKatoH1f M hTame hqv) + Module.finrank K (LinearMap.range f) =
    Module.finrank K (inertiaFixedSubmodule M) at hquot
  change Module.finrank K (LinearMap.ker f) = Module.finrank K (localH0Submodule M) at hker_eq
  linarith

/-- Bijectivity of `(φ_v - 1)|_{V^{I_v}}` iff `H⁰(E_v, V) = ⊥` over a field `K`. -/
theorem blochKatoH1f_bijective_iff_h0_eq_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Function.Bijective (inertiaFixedFrobSubOne M hTame hqv) ↔ localH0Submodule M = ⊥ := by
  rw [← ker_inertiaFixedFrobSubOne_eq_bot_iff M hTame hqv, LinearMap.ker_eq_bot]
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- Over a field `K`, `H¹_f(E_v, V)` is subsingleton iff `H⁰(E_v, V) = ⊥`. -/
theorem subsingleton_blochKatoH1f_iff_h0_eq_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Subsingleton (blochKatoH1f M hTame hqv) ↔ localH0Submodule M = ⊥ := by
  rw [subsingleton_blochKatoH1f_iff_surjective M hTame hqv,
    ← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
    ker_inertiaFixedFrobSubOne_eq_bot_iff M hTame hqv]

/-- Contrapositive form: `Nontrivial (blochKatoH1f M hTame hqv)` iff `H⁰(E_v, V) ≠ ⊥`. -/
theorem nontrivial_blochKatoH1f_iff_h0_ne_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Nontrivial (blochKatoH1f M hTame hqv) ↔ localH0Submodule M ≠ ⊥ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_blochKatoH1f_iff_h0_eq_bot M hTame hqv]
end InertiaFrobField

/-! ### 2. Tame 1-cocycles, coboundaries, and the inflation-restriction exact sequence -/

/-- A concrete 1-cochain pair `(uFrob, wInertia)` on `V`. -/
@[ext]
structure TameInertiaCocycle (V : Type*) where
  /-- Frobenius displacement component `u_frob ∈ V`. -/
  uFrob : V
  /-- Tame inertia displacement component `w_in ∈ V`. -/
  wInertia : V

section TameCohomology
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

instance instZeroTameInertiaCocycle : Zero (TameInertiaCocycle V) := ⟨⟨0, 0⟩⟩
instance instAddTameInertiaCocycle : Add (TameInertiaCocycle V) :=
  ⟨fun a b ↦ ⟨a.uFrob + b.uFrob, a.wInertia + b.wInertia⟩⟩
instance instNegTameInertiaCocycle : Neg (TameInertiaCocycle V) := ⟨fun a ↦ ⟨-a.uFrob, -a.wInertia⟩⟩
instance instSubTameInertiaCocycle : Sub (TameInertiaCocycle V) :=
  ⟨fun a b ↦ ⟨a.uFrob - b.uFrob, a.wInertia - b.wInertia⟩⟩
instance instNSMulTameInertiaCocycle : SMul ℕ (TameInertiaCocycle V) :=
  ⟨fun n a ↦ ⟨n • a.uFrob, n • a.wInertia⟩⟩
instance instZSMulTameInertiaCocycle : SMul ℤ (TameInertiaCocycle V) :=
  ⟨fun z a ↦ ⟨z • a.uFrob, z • a.wInertia⟩⟩
instance instAddCommGroupTameInertiaCocycle : AddCommGroup (TameInertiaCocycle V) where
  add_assoc a b c := TameInertiaCocycle.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  zero_add a := TameInertiaCocycle.ext (zero_add a.1) (zero_add a.2)
  add_zero a := TameInertiaCocycle.ext (add_zero a.1) (add_zero a.2)
  nsmul n a := n • a
  nsmul_zero a := TameInertiaCocycle.ext (zero_smul ℕ a.1) (zero_smul ℕ a.2)
  nsmul_succ n a := TameInertiaCocycle.ext (succ_nsmul a.1 n) (succ_nsmul a.2 n)
  zsmul z a := z • a
  zsmul_zero' a := TameInertiaCocycle.ext (zero_zsmul a.1) (zero_zsmul a.2)
  zsmul_succ' n a :=
    TameInertiaCocycle.ext (SubNegMonoid.zsmul_succ' n a.1) (SubNegMonoid.zsmul_succ' n a.2)
  zsmul_neg' n a :=
    TameInertiaCocycle.ext (SubNegMonoid.zsmul_neg' n a.1) (SubNegMonoid.zsmul_neg' n a.2)
  neg_add_cancel a := TameInertiaCocycle.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
  add_comm a b := TameInertiaCocycle.ext (add_comm a.1 b.1) (add_comm a.2 b.2)
  sub_eq_add_neg a b := TameInertiaCocycle.ext (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)
instance instModuleTameInertiaCocycle : Module R (TameInertiaCocycle V) where
  smul r a := ⟨r • a.uFrob, r • a.wInertia⟩
  one_smul a := TameInertiaCocycle.ext (one_smul R a.1) (one_smul R a.2)
  mul_smul r s a := TameInertiaCocycle.ext (mul_smul r s a.1) (mul_smul r s a.2)
  smul_zero r := TameInertiaCocycle.ext (smul_zero r) (smul_zero r)
  smul_add r a b := TameInertiaCocycle.ext (smul_add r a.1 b.1) (smul_add r a.2 b.2)
  add_smul r s a := TameInertiaCocycle.ext (add_smul r s a.1) (add_smul r s a.2)
  zero_smul a := TameInertiaCocycle.ext (zero_smul R a.1) (zero_smul R a.2)
instance instModuleFiniteTameInertiaCocycle [Module.Finite R V] :
    Module.Finite R (TameInertiaCocycle V) :=
  Module.Finite.equiv
    { toFun := fun p : V × V ↦ ⟨p.1, p.2⟩
      invFun := fun c ↦ (c.1, c.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
@[scoped simp] theorem tameCocycle_zero_uFrob : (0 : TameInertiaCocycle V).uFrob = 0 := rfl
@[scoped simp] theorem tameCocycle_zero_wInertia : (0 : TameInertiaCocycle V).wInertia = 0 := rfl
@[scoped simp] theorem tameCocycle_add_uFrob (a b : TameInertiaCocycle V) :
    (a + b).uFrob = a.uFrob + b.uFrob := rfl
@[scoped simp] theorem tameCocycle_add_wInertia (a b : TameInertiaCocycle V) :
    (a + b).wInertia = a.wInertia + b.wInertia := rfl
@[scoped simp] theorem tameCocycle_sub_uFrob (a b : TameInertiaCocycle V) :
    (a - b).uFrob = a.uFrob - b.uFrob := rfl
@[scoped simp] theorem tameCocycle_sub_wInertia (a b : TameInertiaCocycle V) :
    (a - b).wInertia = a.wInertia - b.wInertia := rfl
@[scoped simp] theorem tameCocycle_smul_uFrob (r : R) (a : TameInertiaCocycle V) :
    (r • a).uFrob = r • a.uFrob := rfl
@[scoped simp] theorem tameCocycle_smul_wInertia (r : R) (a : TameInertiaCocycle V) :
    (r • a).wInertia = r • a.wInertia := rfl

/-- The degree-1 differential `d¹(u, w) = (φ_v - q_v • 1)(w) - q_v • N_v(u)`. -/
def tameCocycleDifferential (M : InertiaFrobModule R V) : TameInertiaCocycle V →ₗ[R] V where
  toFun c := inertiaFrobShift M M.qv c.wInertia - M.qv • M.inertiaOp c.uFrob
  map_add' a b := by
    simp only [tameCocycle_add_uFrob, tameCocycle_add_wInertia, map_add, smul_add]
    abel
  map_smul' r a := by
    rw [RingHom.id_apply, tameCocycle_smul_uFrob, tameCocycle_smul_wInertia, map_smul, map_smul,
      smul_comm M.qv r (M.inertiaOp a.uFrob), smul_sub]
@[scoped simp] theorem tameCocycleDifferential_apply (M : InertiaFrobModule R V)
    (c : TameInertiaCocycle V) :
    tameCocycleDifferential M c =
      inertiaFrobShift M M.qv c.wInertia - M.qv • M.inertiaOp c.uFrob := rfl

/-- Predicate characterizing tame 1-cocycles: `(φ_v - q_v • 1)(w_in) = q_v • N_v(u_frob)`. -/
def IsTameCocycle (M : InertiaFrobModule R V) (c : TameInertiaCocycle V) : Prop :=
  inertiaFrobShift M M.qv c.wInertia = M.qv • M.inertiaOp c.uFrob

/-- Equivalence between `IsTameCocycle M c` and `c ∈ ker(tameCocycleDifferential M)`. -/
theorem isTameCocycle_iff_ker_differential (M : InertiaFrobModule R V)
    (c : TameInertiaCocycle V) :
    IsTameCocycle M c ↔ c ∈ LinearMap.ker (tameCocycleDifferential M) := by
  rw [IsTameCocycle, LinearMap.mem_ker, tameCocycleDifferential_apply, sub_eq_zero]

/-- The `R`-submodule `Z¹(E_v, V) ≤ TameInertiaCocycle V` of tame 1-cocycles. -/
def tameCocycleSubmodule (M : InertiaFrobModule R V) : Submodule R (TameInertiaCocycle V) :=
  LinearMap.ker (tameCocycleDifferential M)
@[scoped simp] theorem mem_tameCocycleSubmodule_iff (M : InertiaFrobModule R V)
    (c : TameInertiaCocycle V) : c ∈ tameCocycleSubmodule M ↔ IsTameCocycle M c :=
  (isTameCocycle_iff_ker_differential M c).symm

/-- The degree-0 principal coboundary `R`-linear map `x ↦ ((φ_v - 1) x, N_v x)`. -/
def tameCoboundaryMap (M : InertiaFrobModule R V) : V →ₗ[R] TameInertiaCocycle V where
  toFun x := ⟨inertiaFrobShift M 1 x, M.inertiaOp x⟩
  map_add' x y := TameInertiaCocycle.ext (map_add _ x y) (map_add _ x y)
  map_smul' r x := TameInertiaCocycle.ext (map_smul _ r x) (map_smul _ r x)
@[scoped simp] theorem tameCoboundaryMap_uFrob (M : InertiaFrobModule R V) (x : V) :
    (tameCoboundaryMap M x).uFrob = M.frob x - x := inertiaFrobShift_one_apply M x
@[scoped simp] theorem tameCoboundaryMap_wInertia (M : InertiaFrobModule R V) (x : V) :
    (tameCoboundaryMap M x).wInertia = M.inertiaOp x := rfl

/-- Exactness in degree zero: `ker(tameCoboundaryMap M) = H⁰(E_v, V)`. -/
theorem ker_tameCoboundaryMap_eq_localH0 (M : InertiaFrobModule R V) :
    LinearMap.ker (tameCoboundaryMap M) = localH0Submodule M := by
  ext x
  rw [LinearMap.mem_ker, TameInertiaCocycle.ext_iff, tameCoboundaryMap_uFrob,
    tameCoboundaryMap_wInertia, tameCocycle_zero_uFrob, tameCocycle_zero_wInertia,
    sub_eq_zero, mem_localH0Submodule_iff]

/-- Every principal coboundary `((φ_v - 1) x, N_v x)` is a tame 1-cocycle when `M` is tame. -/
theorem isTameCocycle_tameCoboundary (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (x : V) : IsTameCocycle M (tameCoboundaryMap M x) := by
  rw [IsTameCocycle, tameCoboundaryMap_wInertia, inertiaFrobShift_qv_inertiaOp M hTame x]
  rfl

/-- The `R`-submodule `B¹(E_v, V) ≤ Z¹(E_v, V)` of principal 1-coboundaries. -/
def tameCoboundaryInZ1 (M : InertiaFrobModule R V) (_hTame : IsTameInertiaFrob M) :
    Submodule R (tameCocycleSubmodule M) :=
  (LinearMap.range (tameCoboundaryMap M)).comap (tameCocycleSubmodule M).subtype
@[scoped simp] theorem mem_tameCoboundaryInZ1_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (z : tameCocycleSubmodule M) :
    z ∈ tameCoboundaryInZ1 M hTame ↔ ∃ x : V, tameCoboundaryMap M x = z.1 := by
  rw [tameCoboundaryInZ1, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]

/-- The local away-from-`p` first cohomology `R`-module `H¹(E_v, V) = Z¹(E_v, V) ⧸ B¹(E_v, V)`. -/
def tameCohomologyH1 (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) : Type _ :=
  tameCocycleSubmodule M ⧸ tameCoboundaryInZ1 M hTame
instance instAddCommGroupTameCohomologyH1 (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) : AddCommGroup (tameCohomologyH1 M hTame) :=
  Submodule.Quotient.addCommGroup _
instance instModuleTameCohomologyH1 (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) : Module R (tameCohomologyH1 M hTame) :=
  Submodule.Quotient.module _

/-- Canonical `R`-linear cohomology class projection `Z¹(E_v, V) →ₗ[R] H¹(E_v, V)`. -/
def tameCohomologyH1Mk (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    tameCocycleSubmodule M →ₗ[R] tameCohomologyH1 M hTame :=
  Submodule.mkQ (tameCoboundaryInZ1 M hTame)

/-- Surjectivity of `tameCohomologyH1Mk M hTame`. -/
theorem tameCohomologyH1Mk_surjective (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) : Function.Surjective (tameCohomologyH1Mk M hTame) :=
  Submodule.mkQ_surjective _
@[scoped simp] theorem tameCohomologyH1Mk_eq_zero_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (z : tameCocycleSubmodule M) :
    tameCohomologyH1Mk M hTame z = 0 ↔ ∃ x : V, tameCoboundaryMap M x = z.1 := by
  change Submodule.Quotient.mk z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_tameCoboundaryInZ1_iff]

/-- The inertia coinvariant `R`-module `V_{I_v} = V ⧸ N_v(V)`. -/
def inertiaCoinvariants (M : InertiaFrobModule R V) : Type _ := V ⧸ LinearMap.range M.inertiaOp
instance instAddCommGroupInertiaCoinvariants (M : InertiaFrobModule R V) :
    AddCommGroup (inertiaCoinvariants M) := Submodule.Quotient.addCommGroup _
instance instModuleInertiaCoinvariants (M : InertiaFrobModule R V) :
    Module R (inertiaCoinvariants M) := Submodule.Quotient.module _

/-- Canonical coinvariant projection `V →ₗ[R] inertiaCoinvariants M`. -/
def inertiaCoinvariantsMk (M : InertiaFrobModule R V) : V →ₗ[R] inertiaCoinvariants M :=
  Submodule.mkQ (LinearMap.range M.inertiaOp)

/-- Surjectivity of `inertiaCoinvariantsMk M`. -/
theorem inertiaCoinvariantsMk_surjective (M : InertiaFrobModule R V) :
    Function.Surjective (inertiaCoinvariantsMk M) := Submodule.mkQ_surjective _
@[scoped simp] theorem inertiaCoinvariantsMk_eq_zero_iff (M : InertiaFrobModule R V) (v : V) :
    inertiaCoinvariantsMk M v = 0 ↔ ∃ y : V, M.inertiaOp y = v := by
  change Submodule.Quotient.mk v = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
instance instModuleFiniteInertiaCoinvariants [Module.Finite R V]
    (M : InertiaFrobModule R V) : Module.Finite R (inertiaCoinvariants M) :=
  Module.Finite.of_surjective (inertiaCoinvariantsMk M) (inertiaCoinvariantsMk_surjective M)

/-- Induced Frobenius `R`-linear endomorphism `φ̄_v` on `V ⧸ N_v(V)`. -/
def coinvariantFrob (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    inertiaCoinvariants M →ₗ[R] inertiaCoinvariants M :=
  Submodule.mapQ (LinearMap.range M.inertiaOp) (LinearMap.range M.inertiaOp) M.frob (by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.qv • M.frob x, (map_smul M.inertiaOp M.qv (M.frob x)).trans (hTame x).symm⟩)
@[scoped simp] theorem coinvariantFrob_mk (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (v : V) :
    coinvariantFrob M hTame (inertiaCoinvariantsMk M v) = inertiaCoinvariantsMk M (M.frob v) := rfl

/-- Shifted Frobenius operator `φ̄_v - q_v • 1` on `V ⧸ N_v(V)`. -/
def coinvariantFrobSubQv (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    inertiaCoinvariants M →ₗ[R] inertiaCoinvariants M where
  toFun q := coinvariantFrob M hTame q - M.qv • q
  map_add' x y := by
    rw [map_add, smul_add]
    abel
  map_smul' r x := by rw [RingHom.id_apply, map_smul, smul_comm M.qv r x, smul_sub]
@[scoped simp] theorem coinvariantFrobSubQv_mk (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (v : V) :
    coinvariantFrobSubQv M hTame (inertiaCoinvariantsMk M v) =
      inertiaCoinvariantsMk M (inertiaFrobShift M M.qv v) := by
  change coinvariantFrob M hTame (inertiaCoinvariantsMk M v) - M.qv • inertiaCoinvariantsMk M v = _
  rw [coinvariantFrob_mk, ← map_smul, ← map_sub]
  rfl

/-- The ramified obstruction target `(V ⧸ N_v V)^{φ_v = q_v} = ker(φ̄_v - q_v • 1)`. -/
def ramifiedTargetSubmodule (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    Submodule R (inertiaCoinvariants M) := LinearMap.ker (coinvariantFrobSubQv M hTame)
@[scoped simp] theorem mk_mem_ramifiedTarget_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (w : V) :
    inertiaCoinvariantsMk M w ∈ ramifiedTargetSubmodule M hTame ↔
      ∃ y : V, M.inertiaOp y = inertiaFrobShift M M.qv w := by
  rw [ramifiedTargetSubmodule, LinearMap.mem_ker, coinvariantFrobSubQv_mk,
    inertiaCoinvariantsMk_eq_zero_iff]

/-- Unramified inflation `R`-linear map `H¹_f(E_v, V) →ₗ[R] H¹(E_v, V)` sending `[u] ↦ [(u, 0)]`. -/
def unramifiedInflationMap (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M)
    (hqv : IsUnit M.qv) : blochKatoH1f M hTame hqv →ₗ[R] tameCohomologyH1 M hTame :=
  Submodule.liftQ (LinearMap.range (inertiaFixedFrobSubOne M hTame hqv))
    { toFun := fun u ↦ tameCohomologyH1Mk M hTame ⟨⟨u.1, 0⟩, by
        rw [mem_tameCocycleSubmodule_iff, IsTameCocycle, map_zero, u.2, smul_zero]⟩
      map_add' := fun u₁ u₂ ↦ by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (TameInertiaCocycle.ext rfl (add_zero 0).symm))
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (TameInertiaCocycle.ext rfl (smul_zero r).symm)) }
    (by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change tameCohomologyH1Mk M hTame _ = 0
      rw [tameCohomologyH1Mk_eq_zero_iff]
      exact ⟨y.1, TameInertiaCocycle.ext ((tameCoboundaryMap_uFrob M y.1).trans
        (coe_inertiaFixedFrobSubOne_apply M hTame hqv y).symm) y.2⟩)

@[scoped simp] theorem unramifiedInflationMap_mk (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (u : inertiaFixedSubmodule M) :
    unramifiedInflationMap M hTame hqv (blochKatoH1fMk M hTame hqv u) =
      tameCohomologyH1Mk M hTame ⟨⟨u.1, 0⟩, by
        rw [mem_tameCocycleSubmodule_iff, IsTameCocycle, map_zero, u.2, smul_zero]⟩ := rfl

/-- Inertia restriction `R`-linear map `H¹(E_v, V) →ₗ[R] (V ⧸ N_v V)^{φ_v = q_v}`. -/
def inertiaRestrictionMap (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    tameCohomologyH1 M hTame →ₗ[R] ramifiedTargetSubmodule M hTame :=
  Submodule.liftQ (tameCoboundaryInZ1 M hTame)
    { toFun := fun z ↦ ⟨inertiaCoinvariantsMk M z.1.wInertia, by
        rw [mk_mem_ramifiedTarget_iff]
        exact ⟨M.qv • z.1.uFrob, (map_smul M.inertiaOp M.qv z.1.uFrob).trans
          ((mem_tameCocycleSubmodule_iff M z.1).mp z.2).symm⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (inertiaCoinvariantsMk M) _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul (inertiaCoinvariantsMk M) r _) }
    (by
      intro z hz
      obtain ⟨x, hx⟩ := (mem_tameCoboundaryInZ1_iff M hTame z).mp hz
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change inertiaCoinvariantsMk M z.1.wInertia = 0
      rw [inertiaCoinvariantsMk_eq_zero_iff]
      exact ⟨x,
        (tameCoboundaryMap_wInertia M x).symm.trans (congrArg TameInertiaCocycle.wInertia hx)⟩)
@[scoped simp] theorem coe_inertiaRestrictionMap_mk (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (z : tameCocycleSubmodule M) :
    ((inertiaRestrictionMap M hTame (tameCohomologyH1Mk M hTame z) :
        ramifiedTargetSubmodule M hTame) : inertiaCoinvariants M) =
      inertiaCoinvariantsMk M z.1.wInertia := rfl

/-- Injectivity of `unramifiedInflationMap M hTame hqv`. -/
theorem unramifiedInflationMap_injective (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Function.Injective (unramifiedInflationMap M hTame hqv) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨u, rfl⟩ := blochKatoH1fMk_surjective M hTame hqv ξ
  rw [LinearMap.mem_ker, unramifiedInflationMap_mk, tameCohomologyH1Mk_eq_zero_iff] at hξ
  obtain ⟨x, hx⟩ := hξ
  rw [blochKatoH1fMk_eq_zero_iff]
  refine ⟨⟨x, congrArg TameInertiaCocycle.wInertia hx⟩, Subtype.ext ?_⟩
  rw [coe_inertiaFixedFrobSubOne_apply, ← tameCoboundaryMap_uFrob]
  exact congrArg TameInertiaCocycle.uFrob hx

/-- Composite vanishing `res ∘ inf = 0` in the inflation-restriction sequence. -/
theorem inertiaRestriction_comp_inflation (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    (inertiaRestrictionMap M hTame).comp (unramifiedInflationMap M hTame hqv) = 0 := by
  ext ξ
  obtain ⟨u, rfl⟩ := blochKatoH1fMk_surjective M hTame hqv ξ
  rw [LinearMap.comp_apply, unramifiedInflationMap_mk, coe_inertiaRestrictionMap_mk,
    LinearMap.zero_apply, Submodule.coe_zero, map_zero]

/-- Exactness `range(unramifiedInflationMap) = ker(inertiaRestrictionMap)` at `H¹(E_v, V)`. -/
theorem range_unramifiedInflation_eq_ker_res (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    LinearMap.range (unramifiedInflationMap M hTame hqv) =
      LinearMap.ker (inertiaRestrictionMap M hTame) := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, inertiaRestriction_comp_inflation M hTame hqv,
      LinearMap.zero_apply]
  · intro η hη
    obtain ⟨z, rfl⟩ := tameCohomologyH1Mk_surjective M hTame η
    have hw0 : inertiaCoinvariantsMk M z.1.wInertia = 0 := by
      simpa [coe_inertiaRestrictionMap_mk] using congrArg Subtype.val (LinearMap.mem_ker.mp hη)
    obtain ⟨x, hx⟩ := (inertiaCoinvariantsMk_eq_zero_iff M z.1.wInertia).mp hw0
    let u' : V := z.1.uFrob - (M.frob x - x)
    have hu'_in : u' ∈ inertiaFixedSubmodule M := by
      rw [mem_inertiaFixedSubmodule_iff]
      have hz_rel := (mem_tameCocycleSubmodule_iff M z.1).mp z.2
      have hcb_rel := inertiaFrobShift_qv_inertiaOp M hTame x
      rw [hx, inertiaFrobShift_one_apply] at hcb_rel
      obtain ⟨qu, hqu⟩ := hqv
      have hdiff : (qu : R) • M.inertiaOp u' = 0 := by
        rw [hqu, show u' = z.1.uFrob - (M.frob x - x) from rfl, map_sub, smul_sub, ← hz_rel,
          ← hcb_rel, sub_self]
      simpa [smul_smul] using congrArg (fun y : V ↦ (↑qu⁻¹ : R) • y) hdiff
    refine ⟨blochKatoH1fMk M hTame hqv ⟨u', hu'_in⟩, ?_⟩
    rw [unramifiedInflationMap_mk, ← sub_eq_zero, ← map_sub, tameCohomologyH1Mk_eq_zero_iff]
    refine ⟨-x, TameInertiaCocycle.ext ?_ ?_⟩
    · rw [tameCoboundaryMap_uFrob, map_neg]
      change -M.frob x - -x = u' - z.1.uFrob
      dsimp only [u']
      abel
    · rw [tameCoboundaryMap_wInertia, map_neg, hx]
      change -z.1.wInertia = 0 - z.1.wInertia
      abel

/-- Unramified `H¹_f` membership criterion: `η ∈ range(inf) ↔ res(η) = 0`. -/
theorem mem_range_unramifiedInflation_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (η : tameCohomologyH1 M hTame) :
    η ∈ LinearMap.range (unramifiedInflationMap M hTame hqv) ↔
      inertiaRestrictionMap M hTame η = 0 := by
  rw [range_unramifiedInflation_eq_ker_res M hTame hqv, LinearMap.mem_ker]

/-- Surjectivity of `inertiaRestrictionMap` onto `(V ⧸ N_v V)^{φ_v = q_v}` when `IsUnit M.qv`. -/
theorem inertiaRestrictionMap_surjective (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Function.Surjective (inertiaRestrictionMap M hTame) := by
  intro target
  obtain ⟨w, hw⟩ := inertiaCoinvariantsMk_surjective M target.1
  have hmem : inertiaCoinvariantsMk M w ∈ ramifiedTargetSubmodule M hTame :=
    hw.symm ▸ target.2
  obtain ⟨y, hy⟩ := (mk_mem_ramifiedTarget_iff M hTame w).mp hmem
  obtain ⟨qu, hqu⟩ := hqv
  let u : V := (↑qu⁻¹ : R) • y
  have hcoc : IsTameCocycle M ⟨u, w⟩ := by
    rw [IsTameCocycle]
    dsimp only [u]
    rw [map_smul, ← hqu, smul_smul, Units.mul_inv, one_smul, hqu, hy]
  exact ⟨tameCohomologyH1Mk M hTame ⟨⟨u, w⟩, (mem_tameCocycleSubmodule_iff M _).mpr hcoc⟩,
    Subtype.ext ((coe_inertiaRestrictionMap_mk M hTame _).trans hw)⟩
end TameCohomology

/-! ### 3. Contragredient Tate-twist duality, pure vanishing, and block GMA extensions -/

section TateDualityAndPurity
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Dual operator `(φ̄_v - q_v • 1)*` on `Dual R (V ⧸ N_v V)`. -/
def tateDualOperator (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    Module.Dual R (inertiaCoinvariants M) →ₗ[R] Module.Dual R (inertiaCoinvariants M) :=
  (coinvariantFrobSubQv M hTame).dualMap
@[scoped simp] theorem tateDualOperator_apply (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (ℓ : Module.Dual R (inertiaCoinvariants M))
    (q : inertiaCoinvariants M) :
    tateDualOperator M hTame ℓ q = ℓ (coinvariantFrob M hTame q - M.qv • q) := rfl

/-- Contragredient Tate-twist invariant submodule `H⁰(E_v, V*(1))`. -/
def tateDualH0Submodule (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) :
    Submodule R (Module.Dual R (inertiaCoinvariants M)) :=
  LinearMap.ker (tateDualOperator M hTame)
@[scoped simp] theorem mem_tateDualH0Submodule_iff (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (ℓ : Module.Dual R (inertiaCoinvariants M)) :
    ℓ ∈ tateDualH0Submodule M hTame ↔
      ∀ q : inertiaCoinvariants M, ℓ (coinvariantFrob M hTame q) = M.qv * ℓ q := by
  rw [tateDualH0Submodule, LinearMap.mem_ker, LinearMap.ext_iff]
  refine forall_congr' fun q ↦ ?_
  rw [tateDualOperator_apply, LinearMap.zero_apply, map_sub, map_smul, smul_eq_mul, sub_eq_zero]

/-- Contragredient inverse-Frobenius characterization of `H⁰(E_v, V*(1))`. -/
theorem mem_tateDualH0_iff_contragredient (M : InertiaFrobModule R V)
    (hTame : IsTameInertiaFrob M) (qvInv : R) (hqv : M.qv * qvInv = 1)
    (ψ : inertiaCoinvariants M ≃ₗ[R] inertiaCoinvariants M)
    (hψ : ψ.toLinearMap = coinvariantFrob M hTame)
    (ℓ : Module.Dual R (inertiaCoinvariants M)) :
    ℓ ∈ tateDualH0Submodule M hTame ↔
      ∀ q : inertiaCoinvariants M, ℓ (ψ.symm q) = qvInv * ℓ q := by
  rw [mem_tateDualH0Submodule_iff]
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · have h1 := h (ψ.symm q)
    rw [← hψ, LinearEquiv.coe_coe, ψ.apply_symm_apply] at h1
    have h2 : qvInv * ℓ q = qvInv * (M.qv * ℓ (ψ.symm q)) := congrArg (qvInv * ·) h1
    rw [← mul_assoc, mul_comm qvInv M.qv, hqv, one_mul] at h2
    exact h2.symm
  · have h1 := h (ψ q)
    rw [ψ.symm_apply_apply] at h1
    have h2 : M.qv * ℓ q = M.qv * (qvInv * ℓ (ψ q)) := congrArg (M.qv * ·) h1
    rw [← mul_assoc, hqv, one_mul, ← LinearEquiv.coe_coe, hψ] at h2
    exact h2.symm

/-- Local pure weight-`-1` hypothesis: `H⁰(E_v, V) = ⊥` and `H⁰(E_v, V*(1)) = ⊥`. -/
def IsPureWeightMinusOne (M : InertiaFrobModule R V) (hTame : IsTameInertiaFrob M) : Prop :=
  localH0Submodule M = ⊥ ∧ tateDualH0Submodule M hTame = ⊥
end TateDualityAndPurity

section TateDualityField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

instance instFiniteDimensionalTameCohomologyH1 [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) : FiniteDimensional K (tameCohomologyH1 M hTame) :=
  Module.Finite.of_surjective (tameCohomologyH1Mk M hTame) (tameCohomologyH1Mk_surjective M hTame)

/-- Contragredient Tate-twist dimension identity for `(V ⧸ N_v V)^{φ_v = q_v}` and `H⁰(V*(1))`. -/
theorem finrank_ramifiedTarget_eq_tateDualH0 [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) :
    Module.finrank K (ramifiedTargetSubmodule M hTame) =
      Module.finrank K (tateDualH0Submodule M hTame) := by
  let T := coinvariantFrobSubQv M hTame
  have hrn1 := LinearMap.finrank_range_add_finrank_ker T
  have hrn2 := LinearMap.finrank_range_add_finrank_ker T.dualMap
  have hdr := LinearMap.finrank_range_dualMap_eq_finrank_range T
  have hdw : Module.finrank K (Module.Dual K (inertiaCoinvariants M)) =
      Module.finrank K (inertiaCoinvariants M) := Subspace.dual_finrank_eq
  change Module.finrank K (LinearMap.ker T) = Module.finrank K (LinearMap.ker T.dualMap)
  linarith

/-- Vanishing equivalence `(V ⧸ N_v V)^{φ_v = q_v} = ⊥ ↔ H⁰(E_v, V*(1)) = ⊥`. -/
theorem ramifiedTarget_eq_bot_iff_tateDualH0_bot [FiniteDimensional K V]
    (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) :
    ramifiedTargetSubmodule M hTame = ⊥ ↔ tateDualH0Submodule M hTame = ⊥ := by
  change LinearMap.ker (coinvariantFrobSubQv M hTame) = ⊥ ↔
    LinearMap.ker (coinvariantFrobSubQv M hTame).dualMap = ⊥
  rw [LinearMap.ker_eq_bot, LinearMap.ker_eq_bot, LinearMap.dualMap_injective_iff,
    LinearMap.injective_iff_surjective]

/-- Spectral criterion: `ker(φ_v - q_v • 1) = ⊥` implies `H⁰(E_v, V*(1)) = ⊥`. -/
theorem tateDualH0_bot_of_ker_frobSubQv_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hker : LinearMap.ker (inertiaFrobShift M M.qv) = ⊥) :
    tateDualH0Submodule M hTame = ⊥ := by
  rw [← ramifiedTarget_eq_bot_iff_tateDualH0_bot M hTame]
  change LinearMap.ker (coinvariantFrobSubQv M hTame) = ⊥
  rw [LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
  have hsurj := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  intro q
  obtain ⟨v, rfl⟩ := inertiaCoinvariantsMk_surjective M q
  obtain ⟨x, hx⟩ := hsurj v
  exact ⟨inertiaCoinvariantsMk M x, (coinvariantFrobSubQv_mk M hTame x).trans (congrArg _ hx)⟩

/-- On an unramified module (`N_v = 0`), `ker(φ_v - q_v • 1) = ⊥ ↔ H⁰(E_v, V*(1)) = ⊥`. -/
theorem ker_frobSubQv_bot_iff_tateDualH0_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hN : M.inertiaOp = 0) :
    LinearMap.ker (inertiaFrobShift M M.qv) = ⊥ ↔
      tateDualH0Submodule M (isTameInertiaFrob_of_inertiaOp_eq_zero M hN) = ⊥ := by
  let hTame := isTameInertiaFrob_of_inertiaOp_eq_zero M hN
  refine ⟨tateDualH0_bot_of_ker_frobSubQv_bot M hTame, fun hbot ↦ ?_⟩
  have hram := (ramifiedTarget_eq_bot_iff_tateDualH0_bot M hTame).mpr hbot
  rw [Submodule.eq_bot_iff] at hram ⊢
  intro v hv
  have hmk : inertiaCoinvariantsMk M v ∈ ramifiedTargetSubmodule M hTame :=
    (mk_mem_ramifiedTarget_iff M hTame v).mpr
      ⟨0, (map_zero M.inertiaOp).trans (LinearMap.mem_ker.mp hv).symm⟩
  obtain ⟨y, hy⟩ := (inertiaCoinvariantsMk_eq_zero_iff M v).mp (hram _ hmk)
  rw [← hy, hN, LinearMap.zero_apply]

/-- Spectral sufficient condition for `IsPureWeightMinusOne`. -/
theorem isPureWeightMinusOne_of_ker_eq_bot [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (h1 : LinearMap.ker (inertiaFrobShift M 1) = ⊥)
    (hq : LinearMap.ker (inertiaFrobShift M M.qv) = ⊥) : IsPureWeightMinusOne M hTame :=
  ⟨localH0Submodule_eq_bot_of_ker_eq_bot M h1, tateDualH0_bot_of_ker_frobSubQv_bot M hTame hq⟩

/-- Local away-from-`p` Euler-Poincare dimension formula (Jannsen). -/
theorem finrank_tameCohomologyH1_euler_poincare [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Module.finrank K (tameCohomologyH1 M hTame) =
      Module.finrank K (localH0Submodule M) + Module.finrank K (tateDualH0Submodule M hTame) := by
  let res := inertiaRestrictionMap M hTame
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  have hrng : Module.finrank K (LinearMap.range res) =
      Module.finrank K (tateDualH0Submodule M hTame) := by
    rw [LinearMap.range_eq_top.mpr (inertiaRestrictionMap_surjective M hTame hqv), finrank_top,
      finrank_ramifiedTarget_eq_tateDualH0 M hTame]
  have hker : Module.finrank K (LinearMap.ker res) = Module.finrank K (localH0Submodule M) := by
    rw [← range_unramifiedInflation_eq_ker_res M hTame hqv,
      LinearMap.finrank_range_of_inj (unramifiedInflationMap_injective M hTame hqv),
      finrank_blochKatoH1f_eq_localH0 M hTame hqv]
  linarith

/-- Bellaiche-Chenevier Prop. 8.2.5 local vanishing equivalence `Subsingleton H¹ ↔ Pure`. -/
theorem subsingleton_tameH1_iff_pureWeightMinusOne [FiniteDimensional K V]
    (M : InertiaFrobModule K V) (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) :
    Subsingleton (tameCohomologyH1 M hTame) ↔ IsPureWeightMinusOne M hTame := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hh0, hdual⟩ ↦ ⟨fun a b ↦ ?_⟩⟩
  · have h1f_sub := (unramifiedInflationMap_injective M hTame hqv).subsingleton
    have hram_bot : ramifiedTargetSubmodule M hTame = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨η, hη⟩ := inertiaRestrictionMap_surjective M hTame hqv ⟨y, hy⟩
      rw [hsub.elim η 0, map_zero] at hη
      exact (congrArg Subtype.val hη).symm
    exact ⟨(subsingleton_blochKatoH1f_iff_h0_eq_bot M hTame hqv).mp h1f_sub,
      (ramifiedTarget_eq_bot_iff_tateDualH0_bot M hTame).mp hram_bot⟩
  · have h1f_sub := (subsingleton_blochKatoH1f_iff_h0_eq_bot M hTame hqv).mpr hh0
    have hram_bot := (ramifiedTarget_eq_bot_iff_tateDualH0_bot M hTame).mpr hdual
    rw [Submodule.eq_bot_iff] at hram_bot
    have hmem : ∀ c, c ∈ LinearMap.range (unramifiedInflationMap M hTame hqv) := fun c ↦
      (mem_range_unramifiedInflation_iff M hTame hqv c).mpr
        (Subtype.ext (hram_bot _ (inertiaRestrictionMap M hTame c).2))
    obtain ⟨xa, rfl⟩ := hmem a
    obtain ⟨xb, rfl⟩ := hmem b
    rw [h1f_sub.elim xa xb]

/-- Under `IsPureWeightMinusOne`, every class in `H¹(E_v, V)` vanishes and lies in `H¹_f`. -/
theorem pure_every_class_mem_blochKatoH1f [FiniteDimensional K V] (M : InertiaFrobModule K V)
    (hTame : IsTameInertiaFrob M) (hqv : IsUnit M.qv) (hPure : IsPureWeightMinusOne M hTame)
    (z : tameCocycleSubmodule M) :
    tameCohomologyH1Mk M hTame z = 0 ∧
      tameCohomologyH1Mk M hTame z ∈ LinearMap.range (unramifiedInflationMap M hTame hqv) ∧
      ∃ x : V, tameCoboundaryMap M x = z.1 := by
  have hz0 := ((subsingleton_tameH1_iff_pureWeightMinusOne M hTame hqv).mpr hPure).elim
    (tameCohomologyH1Mk M hTame z) 0
  refine ⟨hz0, ?_, (tameCohomologyH1Mk_eq_zero_iff M hTame z).mp hz0⟩
  rw [hz0]
  exact Submodule.zero_mem _
end TateDualityField

/-- Concrete `2 × 2` block-upper-triangular Frobenius-inertia GMA extension tuple. -/
structure BlockExt1fHom (R V₁ V₂ : Type*) [CommRing R] [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] where
  /-- Residue norm scalar `q_v ∈ R` at the finite place `v ∤ p`. -/
  qv : R
  /-- Upper-left diagonal Frobenius endomorphism `Φ₁ : V₁ →ₗ[R] V₁`. -/
  frobLeft : V₁ →ₗ[R] V₁
  /-- Invertible lower-right diagonal Frobenius automorphism `Φ₂ : V₂ ≃ₗ[R] V₂`. -/
  frobRight : V₂ ≃ₗ[R] V₂
  /-- Upper-right off-diagonal Frobenius block `U : V₂ →ₗ[R] V₁`. -/
  frobUpper : V₂ →ₗ[R] V₁
  /-- Upper-left diagonal inertia endomorphism `N₁ : V₁ →ₗ[R] V₁`. -/
  inertiaLeft : V₁ →ₗ[R] V₁
  /-- Lower-right diagonal inertia endomorphism `N₂ : V₂ →ₗ[R] V₂`. -/
  inertiaRight : V₂ →ₗ[R] V₂
  /-- Upper-right off-diagonal inertia block `N₁₂ : V₂ →ₗ[R] V₁`. -/
  inertiaUpper : V₂ →ₗ[R] V₁

section BlockGMAExtension
variable {R V₁ V₂ : Type*} [CommRing R] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂]

/-- Upper-left diagonal `InertiaFrobModule` `(q_v, Φ₁, N₁)` on `V₁`. -/
def blockLeftModule (B : BlockExt1fHom R V₁ V₂) : InertiaFrobModule R V₁ :=
  ⟨B.qv, B.frobLeft, B.inertiaLeft⟩
@[scoped simp] theorem blockLeftModule_frob_apply (B : BlockExt1fHom R V₁ V₂) (v₁ : V₁) :
    (blockLeftModule B).frob v₁ = B.frobLeft v₁ := rfl

/-- Lower-right diagonal `InertiaFrobModule` `(q_v, Φ₂, N₂)` on `V₂`. -/
def blockRightModule (B : BlockExt1fHom R V₁ V₂) : InertiaFrobModule R V₂ :=
  ⟨B.qv, B.frobRight.toLinearMap, B.inertiaRight⟩
@[scoped simp] theorem blockRightModule_frob_apply (B : BlockExt1fHom R V₁ V₂) (v₂ : V₂) :
    (blockRightModule B).frob v₂ = B.frobRight v₂ := rfl

/-- Total block-upper-triangular `InertiaFrobModule` on `V₁ × V₂`. -/
def blockTotalModule (B : BlockExt1fHom R V₁ V₂) : InertiaFrobModule R (V₁ × V₂) where
  qv := B.qv
  frob :=
    { toFun := fun p ↦ (B.frobLeft p.1 + B.frobUpper p.2, B.frobRight p.2)
      map_add' := fun p q ↦ Prod.ext (by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel) (map_add B.frobRight p.2 q.2)
      map_smul' := fun r p ↦ Prod.ext (by simp [map_smul, smul_add]) (map_smul B.frobRight r p.2) }
  inertiaOp :=
    { toFun := fun p ↦ (B.inertiaLeft p.1 + B.inertiaUpper p.2, B.inertiaRight p.2)
      map_add' := fun p q ↦ Prod.ext (by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel) (map_add B.inertiaRight p.2 q.2)
      map_smul' := fun r p ↦ Prod.ext (by simp [map_smul, smul_add])
        (map_smul B.inertiaRight r p.2) }

/-- Induced internal-Hom representation `Hom_R(V₂, V₁)`. -/
def homAdjointModule (B : BlockExt1fHom R V₁ V₂) : InertiaFrobModule R (V₂ →ₗ[R] V₁) where
  qv := B.qv
  frob :=
    { toFun := fun X ↦ B.frobLeft.comp (X.comp B.frobRight.symm.toLinearMap)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  inertiaOp :=
    { toFun := fun X ↦ B.inertiaLeft.comp X - X.comp B.inertiaRight
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add]
        abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          RingHom.id_apply, map_smul, smul_sub] }

private theorem inertiaRight_frobRight_symm (B : BlockExt1fHom R V₁ V₂)
    (hR : IsTameInertiaFrob (blockRightModule B)) (y : V₂) :
    B.inertiaRight (B.frobRight.symm y) = B.qv • B.frobRight.symm (B.inertiaRight y) := by
  apply B.frobRight.injective
  have h1 : B.frobRight (B.inertiaRight (B.frobRight.symm y)) =
      B.qv • B.inertiaRight (B.frobRight (B.frobRight.symm y)) := hR (B.frobRight.symm y)
  rw [B.frobRight.apply_symm_apply] at h1
  rw [h1, map_smul, B.frobRight.apply_symm_apply]

/-- Diagonal tameness implies tameness of `homAdjointModule B`. -/
theorem isTame_homAdjointModule (B : BlockExt1fHom R V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B)) :
    IsTameInertiaFrob (homAdjointModule B) := by
  have hL' : ∀ v, B.frobLeft (B.inertiaLeft v) = B.qv • B.inertiaLeft (B.frobLeft v) := hL
  intro X
  ext y
  change B.frobLeft (B.inertiaLeft (X (B.frobRight.symm y)) -
      X (B.inertiaRight (B.frobRight.symm y))) =
    B.qv • (B.inertiaLeft (B.frobLeft (X (B.frobRight.symm y))) -
      B.frobLeft (X (B.frobRight.symm (B.inertiaRight y))))
  rw [map_sub, hL' _, inertiaRight_frobRight_symm B hR y, map_smul, map_smul, smul_sub]

/-- Extension 1-cochain `(U ∘ Φ₂⁻¹, N₁₂)` extracted from `B`. -/
def blockExt1fCocycle (B : BlockExt1fHom R V₁ V₂) : TameInertiaCocycle (V₂ →ₗ[R] V₁) :=
  ⟨B.frobUpper.comp B.frobRight.symm.toLinearMap, B.inertiaUpper⟩

/-- Under diagonal tameness, `blockTotalModule B` is tame iff `blockExt1fCocycle B` is a cocycle. -/
theorem isTame_blockTotal_iff_cocycle (B : BlockExt1fHom R V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B)) :
    IsTameInertiaFrob (blockTotalModule B) ↔
      IsTameCocycle (homAdjointModule B) (blockExt1fCocycle B) := by
  refine ⟨fun hTot ↦ ?_, fun hCoc ⟨v₁, v₂⟩ ↦ Prod.ext ?_ (hR v₂)⟩
  · rw [IsTameCocycle]
    ext y
    have h0 := congrArg Prod.fst (hTot (0, B.frobRight.symm y))
    dsimp only [blockTotalModule, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst] at h0
    rw [map_zero, map_zero, zero_add, zero_add, B.frobRight.apply_symm_apply,
      inertiaRight_frobRight_symm B hR y, map_smul, smul_add] at h0
    change B.frobLeft (B.inertiaUpper (B.frobRight.symm y)) - B.qv • B.inertiaUpper y =
      B.qv • (B.inertiaLeft (B.frobUpper (B.frobRight.symm y)) -
        B.frobUpper (B.frobRight.symm (B.inertiaRight y)))
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr h0
  · dsimp only [blockTotalModule, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst]
    have h1 : B.frobLeft (B.inertiaLeft v₁) = B.qv • B.inertiaLeft (B.frobLeft v₁) := hL v₁
    have hy : B.frobLeft (B.inertiaUpper (B.frobRight.symm (B.frobRight v₂))) -
        B.qv • B.inertiaUpper (B.frobRight v₂) =
      B.qv • (B.inertiaLeft (B.frobUpper (B.frobRight.symm (B.frobRight v₂))) -
        B.frobUpper (B.frobRight.symm (B.inertiaRight (B.frobRight v₂)))) :=
      LinearMap.congr_fun hCoc (B.frobRight v₂)
    have hsym := inertiaRight_frobRight_symm B hR (B.frobRight v₂)
    rw [B.frobRight.symm_apply_apply] at hy hsym
    rw [smul_sub, ← map_smul B.frobUpper, ← hsym] at hy
    have h2 := sub_eq_sub_iff_add_eq_add.mp hy
    rw [map_add, map_add, smul_add, smul_add, h1, add_assoc, h2, ← add_assoc]

/-- Unipotent block change-of-basis shear shifting `(U, N₁₂)` by `X : V₂ →ₗ[R] V₁`. -/
def blockGaugeShift (B : BlockExt1fHom R V₁ V₂) (X : V₂ →ₗ[R] V₁) : BlockExt1fHom R V₁ V₂ :=
  ⟨B.qv, B.frobLeft, B.frobRight,
    B.frobUpper + B.frobLeft.comp X - X.comp B.frobRight.toLinearMap,
    B.inertiaLeft, B.inertiaRight,
    B.inertiaUpper + B.inertiaLeft.comp X - X.comp B.inertiaRight⟩

/-- Unipotent block gauge shear shifts `blockExt1fCocycle B` by `d⁰(X)`. -/
theorem blockExt1fCocycle_gaugeShift (B : BlockExt1fHom R V₁ V₂) (X : V₂ →ₗ[R] V₁) :
    blockExt1fCocycle (blockGaugeShift B X) =
      blockExt1fCocycle B + tameCoboundaryMap (homAdjointModule B) X := by
  ext y
  · rw [tameCocycle_add_uFrob, tameCoboundaryMap_uFrob]
    dsimp [blockExt1fCocycle, blockGaugeShift, homAdjointModule]
    rw [B.frobRight.apply_symm_apply]
    abel
  · rw [tameCocycle_add_wInertia, tameCoboundaryMap_wInertia]
    dsimp [blockExt1fCocycle, blockGaugeShift, homAdjointModule]
    abel

/-- Cohomology class `[blockExt1fCocycle B] ∈ H¹(E_v, Hom_R(V₂, V₁))` of a tame GMA extension. -/
def blockExt1fClass (B : BlockExt1fHom R V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B))
    (hTot : IsTameInertiaFrob (blockTotalModule B)) :
    tameCohomologyH1 (homAdjointModule B) (isTame_homAdjointModule B hL hR) :=
  tameCohomologyH1Mk (homAdjointModule B) (isTame_homAdjointModule B hL hR)
    ⟨blockExt1fCocycle B, (mem_tameCocycleSubmodule_iff _ _).mpr
      ((isTame_blockTotal_iff_cocycle B hL hR).mp hTot)⟩

/-- Gauge invariance of `blockExt1fClass` under unipotent upper-triangular conjugation. -/
theorem blockExt1fClass_gauge_invariant (B : BlockExt1fHom R V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B))
    (hTot : IsTameInertiaFrob (blockTotalModule B)) (X : V₂ →ₗ[R] V₁) :
    tameCohomologyH1Mk (homAdjointModule B) (isTame_homAdjointModule B hL hR)
      ⟨blockExt1fCocycle (blockGaugeShift B X), by
        rw [blockExt1fCocycle_gaugeShift B X]
        exact Submodule.add_mem (tameCocycleSubmodule (homAdjointModule B))
          ((mem_tameCocycleSubmodule_iff _ _).mpr ((isTame_blockTotal_iff_cocycle B hL hR).mp hTot))
          ((mem_tameCocycleSubmodule_iff _ _).mpr
            (isTameCocycle_tameCoboundary _ (isTame_homAdjointModule B hL hR) X))⟩ =
      blockExt1fClass B hL hR hTot := by
  rw [blockExt1fClass, ← sub_eq_zero, ← map_sub, tameCohomologyH1Mk_eq_zero_iff]
  refine ⟨X, ?_⟩
  change tameCoboundaryMap (homAdjointModule B) X =
    blockExt1fCocycle (blockGaugeShift B X) - blockExt1fCocycle B
  rw [blockExt1fCocycle_gaugeShift B X, add_sub_cancel_left]

/-- Automatic `H¹_f` membership for inertia-trivial (`N₁₂ = 0`) block GMA extensions. -/
theorem blockExt1fClass_mem_h1f_of_inertia_zero (B : BlockExt1fHom R V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B))
    (hTot : IsTameInertiaFrob (blockTotalModule B)) (hqv : IsUnit (homAdjointModule B).qv)
    (hN12 : B.inertiaUpper = 0) :
    blockExt1fClass B hL hR hTot ∈
      LinearMap.range (unramifiedInflationMap (homAdjointModule B)
        (isTame_homAdjointModule B hL hR) hqv) := by
  rw [mem_range_unramifiedInflation_iff]
  apply Subtype.ext
  rw [blockExt1fClass, coe_inertiaRestrictionMap_mk]
  change inertiaCoinvariantsMk (homAdjointModule B) B.inertiaUpper = 0
  rw [hN12, map_zero]
end BlockGMAExtension

section BlockGMAField
variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]

/-- At any pure weight-`-1` finite place `v ∤ p`, `blockExt1fClass B = 0` and lies in `H¹_f`. -/
theorem blockExt1fClass_mem_h1f_of_pure (B : BlockExt1fHom K V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B))
    (hTot : IsTameInertiaFrob (blockTotalModule B)) (hqv : IsUnit (homAdjointModule B).qv)
    (hPure : IsPureWeightMinusOne (homAdjointModule B) (isTame_homAdjointModule B hL hR)) :
    blockExt1fClass B hL hR hTot = 0 ∧
      blockExt1fClass B hL hR hTot ∈
        LinearMap.range (unramifiedInflationMap (homAdjointModule B)
          (isTame_homAdjointModule B hL hR) hqv) := by
  have h := pure_every_class_mem_blochKatoH1f (homAdjointModule B)
    (isTame_homAdjointModule B hL hR) hqv hPure ⟨blockExt1fCocycle B,
      (mem_tameCocycleSubmodule_iff _ _).mpr ((isTame_blockTotal_iff_cocycle B hL hR).mp hTot)⟩
  exact ⟨h.1, h.2.1⟩

/-- Bellaiche-Chenevier Prop. 8.2.5 uniform away-from-`p` control across all `v ∤ p`. -/
theorem blockExt1f_all_places_unramified_control (B : BlockExt1fHom K V₁ V₂)
    (hL : IsTameInertiaFrob (blockLeftModule B)) (hR : IsTameInertiaFrob (blockRightModule B))
    (hTot : IsTameInertiaFrob (blockTotalModule B)) (hqv : IsUnit (homAdjointModule B).qv)
    (hPlace : B.inertiaUpper = 0 ∨
      IsPureWeightMinusOne (homAdjointModule B) (isTame_homAdjointModule B hL hR)) :
    blockExt1fClass B hL hR hTot ∈
      LinearMap.range (unramifiedInflationMap (homAdjointModule B)
        (isTame_homAdjointModule B hL hR) hqv) :=
  hPlace.elim (blockExt1fClass_mem_h1f_of_inertia_zero B hL hR hTot hqv)
    fun hPure ↦ (blockExt1fClass_mem_h1f_of_pure B hL hR hTot hqv hPure).2
end BlockGMAField

/-! ### 4. Closed ground realizations and sharpness counterexamples -/

section GroundRealizationsAndSharpness

/-- Invertible non-scalar diagonal `2 × 2` linear automorphism on `Fin 2 → ℚ`. -/
def diagLinearEquiv (a b aInv bInv : ℚ) (ha : a * aInv = 1) (hb : b * bInv = 1) :
    (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  { Matrix.toLin' (Matrix.of ![![a, 0], ![0, b]]) with
    invFun := Matrix.toLin' (Matrix.of ![![aInv, 0], ![0, bInv]])
    left_inv := fun v ↦ funext fun i ↦ by
      fin_cases i
      · suffices a * v 0 * aInv = v 0 by simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        rw [show a * v 0 * aInv = (a * aInv) * v 0 by ring, ha, one_mul]
      · suffices b * v 1 * bInv = v 1 by simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        rw [show b * v 1 * bInv = (b * bInv) * v 1 by ring, hb, one_mul]
    right_inv := fun v ↦ funext fun i ↦ by
      fin_cases i
      · suffices aInv * v 0 * a = v 0 by simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        rw [show aInv * v 0 * a = (a * aInv) * v 0 by ring, ha, one_mul]
      · suffices bInv * v 1 * b = v 1 by simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        rw [show bInv * v 1 * b = (b * bInv) * v 1 by ring, hb, one_mul] }

private theorem ker_upperTriShiftQ_eq_bot (q a b d c : ℚ)
    (N : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (ha : a ≠ c) (hd : d ≠ c) :
    LinearMap.ker (inertiaFrobShift ⟨q, Matrix.toLin' (Matrix.of ![![a, b], ![0, d]]), N⟩ c) =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h0 : a * v 0 + b * v 1 - c * v 0 = 0 := by
    simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] using
      congrFun (LinearMap.mem_ker.mp hv) 0
  have h1 : d * v 1 - c * v 1 = 0 := by
    simpa [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] using
      congrFun (LinearMap.mem_ker.mp hv) 1
  have hv1 : v 1 = 0 :=
    (mul_eq_zero.mp (show (d - c) * v 1 = 0 by linarith)).resolve_left (sub_ne_zero.mpr hd)
  rw [hv1, mul_zero, add_zero] at h0
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.mp (show (a - c) * v 0 = 0 by linarith)).resolve_left (sub_ne_zero.mpr ha)
  funext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- Closed ramified pure weight-`-1` ground `InertiaFrobModule` over `ℚ` at `q_v = 5`. -/
def pureGroundRepQ : InertiaFrobModule ℚ (Fin 2 → ℚ) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![10, 0], ![0, 2]]), Matrix.toLin' (Matrix.of ![![0, 1], ![0, 0]])⟩
/-- Closed ground `TameInertiaCocycle` over `Fin 2 → ℚ` realized on `pureGroundRepQ`. -/
def pureGroundCocycleQ : TameInertiaCocycle (Fin 2 → ℚ) := ⟨![9, 1], ![1, 0]⟩

/-- Tame Frobenius-inertia commutation `φ_v N_v = 5 N_v φ_v` on `pureGroundRepQ`. -/
theorem pureGroundRepQ_tame : IsTameInertiaFrob pureGroundRepQ := fun v ↦ funext fun i ↦ by
  fin_cases i
  · simp [pureGroundRepQ, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · simp [pureGroundRepQ, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]

/-- `pureGroundRepQ` is ramified, satisfies `IsPureWeightMinusOne`, and has `H¹ = 0`. -/
theorem pureGroundRepQ_pure_vanishing :
    pureGroundRepQ.qv = 5 ∧
      pureGroundRepQ.inertiaOp ![0, 1] 0 = 1 ∧
      IsPureWeightMinusOne pureGroundRepQ pureGroundRepQ_tame ∧
      Subsingleton (tameCohomologyH1 pureGroundRepQ pureGroundRepQ_tame) := by
  have h1 := ker_upperTriShiftQ_eq_bot 5 10 0 2 1 pureGroundRepQ.inertiaOp
    (by norm_num) (by norm_num)
  have hq := ker_upperTriShiftQ_eq_bot 5 10 0 2 5 pureGroundRepQ.inertiaOp
    (by norm_num) (by norm_num)
  have hPure := isPureWeightMinusOne_of_ker_eq_bot pureGroundRepQ pureGroundRepQ_tame h1 hq
  refine ⟨rfl, ?_, hPure, (subsingleton_tameH1_iff_pureWeightMinusOne pureGroundRepQ
    pureGroundRepQ_tame (by norm_num [pureGroundRepQ])).mpr hPure⟩
  simp [pureGroundRepQ, Matrix.toLin'_apply]

/-- Explicit coboundary realization of `pureGroundCocycleQ` under `pureGroundRepQ`. -/
theorem pureGroundCocycleQ_coboundary :
    pureGroundCocycleQ.uFrob 0 = 9 ∧
      pureGroundCocycleQ.wInertia 0 = 1 ∧
      IsTameCocycle pureGroundRepQ pureGroundCocycleQ ∧
      tameCoboundaryMap pureGroundRepQ ![1, 1] = pureGroundCocycleQ := by
  have hcb : tameCoboundaryMap pureGroundRepQ ![1, 1] = pureGroundCocycleQ := by
    refine TameInertiaCocycle.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      · simp [pureGroundRepQ, pureGroundCocycleQ, Matrix.toLin'_apply]
        norm_num
      · simp [pureGroundRepQ, pureGroundCocycleQ, Matrix.toLin'_apply]
        norm_num
    · fin_cases i
      · simp [pureGroundRepQ, pureGroundCocycleQ, Matrix.toLin'_apply]
      · simp [pureGroundRepQ, pureGroundCocycleQ, Matrix.toLin'_apply]
  refine ⟨rfl, rfl, ?_, hcb⟩
  rw [← hcb]
  exact isTameCocycle_tameCoboundary pureGroundRepQ pureGroundRepQ_tame ![1, 1]

/-- Second closed ground `InertiaFrobModule` over `ZMod 7` at `q_v = 5`. -/
def pureGroundRepMod7 : InertiaFrobModule (ZMod 7) (Fin 2 → ZMod 7) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![3, 0], ![0, 2]]), Matrix.toLin' (Matrix.of ![![0, 1], ![0, 0]])⟩

/-- Tame Frobenius-inertia commutation on `pureGroundRepMod7`. -/
theorem pureGroundRepMod7_tame : IsTameInertiaFrob pureGroundRepMod7 := fun v ↦ funext fun i ↦ by
  fin_cases i
  · simp [pureGroundRepMod7, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two,
      show (3 : ZMod 7) = 5 * 2 by decide]
    ring
  · simp [pureGroundRepMod7, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]

/-- Over `ZMod 7`, `pureGroundRepMod7` has `H⁰ = ⊥` and Tamagawa cardinality `|H¹_f| = 1`. -/
theorem pureGroundRepMod7_h1f_card_one :
    pureGroundRepMod7.frob ![1, 0] 0 = 3 ∧
      localH0Submodule pureGroundRepMod7 = ⊥ ∧
      Nat.card (blochKatoH1f pureGroundRepMod7 pureGroundRepMod7_tame
        (show IsUnit pureGroundRepMod7.qv from ⟨⟨5, 3, by decide, by decide⟩, rfl⟩)) = 1 := by
  have hh0 : localH0Submodule pureGroundRepMod7 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hf, hn⟩ := (mem_localH0Submodule_iff pureGroundRepMod7 v).mp hv
    have hv1 : v 1 = 0 := by
      simpa [pureGroundRepMod7, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] using
        congrFun hn 0
    have h0 : 3 * v 0 = v 0 := by
      simpa [pureGroundRepMod7, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two] using
        congrFun hf 0
    have hsub : (2 : ZMod 7) * v 0 = 0 := by
      calc (2 : ZMod 7) * v 0 = 3 * v 0 - v 0 := by ring
        _ = 0 := sub_eq_zero.mpr h0
    have hmul : (4 : ZMod 7) * ((2 : ZMod 7) * v 0) = (4 : ZMod 7) * 0 := congrArg (4 * ·) hsub
    rw [← mul_assoc, show (4 : ZMod 7) * 2 = 1 by decide, one_mul, mul_zero] at hmul
    funext i
    fin_cases i
    · exact hmul
    · exact hv1
  have hsub0 : Subsingleton (localH0Submodule pureGroundRepMod7) :=
    ⟨fun a b ↦ Subtype.ext (((Submodule.eq_bot_iff _).mp hh0 a.1 a.2).trans
      ((Submodule.eq_bot_iff _).mp hh0 b.1 b.2).symm)⟩
  refine ⟨by simp [pureGroundRepMod7, Matrix.toLin'_apply], hh0, ?_⟩
  rw [natCard_blochKatoH1f_eq_localH0]
  exact @Nat.card_unique (localH0Submodule pureGroundRepMod7) ⟨0⟩ hsub0

/-- Closed unramified non-scalar ground `BlockExt1fHom` over `ℚ` with `N₁₂ = 0`. -/
def unramifiedBlockGroundQ : BlockExt1fHom ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![2, 1], ![0, 3]]),
    diagLinearEquiv 2 7 (1 / 2) (1 / 7) (by norm_num) (by norm_num),
    Matrix.toLin' (Matrix.of ![![1, 0], ![0, 0]]), 0, 0, 0⟩
/-- Field projections and automatic `H¹_f` membership for `unramifiedBlockGroundQ`. -/
theorem unramifiedBlockGroundQ_in_h1f :
    unramifiedBlockGroundQ.qv = 5 ∧ unramifiedBlockGroundQ.frobLeft ![1, 0] 0 = 2 ∧
      diagLinearEquiv 2 7 (1 / 2) (1 / 7) (by norm_num) (by norm_num) ![1, 0] 0 = 2 ∧
      blockExt1fClass unramifiedBlockGroundQ
        (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
        (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
        (isTameInertiaFrob_of_inertiaOp_eq_zero (blockTotalModule unramifiedBlockGroundQ)
          (LinearMap.ext fun p ↦ Prod.ext (by simp [blockTotalModule, unramifiedBlockGroundQ])
            (by simp [blockTotalModule, unramifiedBlockGroundQ]))) ∈
        LinearMap.range (unramifiedInflationMap (homAdjointModule unramifiedBlockGroundQ)
          (isTame_homAdjointModule unramifiedBlockGroundQ
            (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
            (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl))
          (by norm_num [homAdjointModule, unramifiedBlockGroundQ])) := by
  refine ⟨rfl, ?_, ?_, blockExt1fClass_mem_h1f_of_inertia_zero unramifiedBlockGroundQ _ _ _ _ rfl⟩
  · simp [unramifiedBlockGroundQ, Matrix.toLin'_apply]
  · simp [diagLinearEquiv, Matrix.toLin'_apply]
/-- Upper-block, right-Frobenius, and inertia projections for `unramifiedBlockGroundQ`. -/
theorem unramifiedBlockGroundQ_upper_and_inertia :
    unramifiedBlockGroundQ.frobRight ![1, 0] 0 = 2 ∧
      unramifiedBlockGroundQ.frobUpper ![1, 0] 0 = 1 ∧
      unramifiedBlockGroundQ.inertiaLeft = 0 ∧ unramifiedBlockGroundQ.inertiaRight = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [unramifiedBlockGroundQ, diagLinearEquiv, Matrix.toLin'_apply]
  · simp [unramifiedBlockGroundQ, Matrix.toLin'_apply]

/-- Non-scalar weight-zero unramified ground module over `ℚ` with eigenvalue `1`. -/
def weightZeroGroundRepQ : InertiaFrobModule ℚ (Fin 2 → ℚ) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![1, 1], ![0, 3]]), 0⟩
/-- Sharpness (a): at weight `0` (`H⁰(E_v, V) ≠ ⊥`), `H¹_f(E_v, V)` is nontrivial (`≠ 0`). -/
theorem sharpness_ext1f_weight_zero_trivial_rep :
    ![1, 0] ∈ localH0Submodule weightZeroGroundRepQ ∧
      localH0Submodule weightZeroGroundRepQ ≠ ⊥ ∧
      Nontrivial (blochKatoH1f weightZeroGroundRepQ
        (isTameInertiaFrob_of_inertiaOp_eq_zero weightZeroGroundRepQ rfl)
        (by norm_num [weightZeroGroundRepQ])) := by
  have hmem : (![1, 0] : Fin 2 → ℚ) ∈ localH0Submodule weightZeroGroundRepQ := by
    rw [mem_localH0Submodule_iff]
    refine ⟨funext fun i ↦ ?_, rfl⟩
    fin_cases i
    · simp [weightZeroGroundRepQ, Matrix.toLin'_apply]
    · simp [weightZeroGroundRepQ, Matrix.toLin'_apply]
  have hne : localH0Submodule weightZeroGroundRepQ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    norm_num at h0
  exact ⟨hmem, hne, (nontrivial_blochKatoH1f_iff_h0_ne_bot weightZeroGroundRepQ _ _).mpr hne⟩

/-- Non-scalar Kummer weight-`-2` ground module over `ℚ` with `φ_v = [[5, 1], [0, 2]]`. -/
def kummerGroundRepQ : InertiaFrobModule ℚ (Fin 2 → ℚ) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![5, 1], ![0, 2]]), 0⟩
/-- Ramified Kummer 1-cocycle `(0, ![1, 0])` on `kummerGroundRepQ`. -/
def kummerGroundCocycleQ : TameInertiaCocycle (Fin 2 → ℚ) := ⟨0, ![1, 0]⟩
/-- Cocycle verification for `kummerGroundCocycleQ` on `kummerGroundRepQ`. -/
theorem kummerGroundCocycleQ_isTame : IsTameCocycle kummerGroundRepQ kummerGroundCocycleQ := by
  rw [IsTameCocycle]
  funext i
  fin_cases i
  · simp [kummerGroundRepQ, kummerGroundCocycleQ, Matrix.toLin'_apply]
  · simp [kummerGroundRepQ, kummerGroundCocycleQ, Matrix.toLin'_apply]

/-- Sharpness (b): `H⁰(V) = ⊥` while `H⁰(V*(1)) ≠ ⊥` lets `kummerGroundCocycleQ` escape `H¹_f`. -/
theorem sharpness_ext1f_kummer_cyclotomic_ramified :
    localH0Submodule kummerGroundRepQ = ⊥ ∧
      tateDualH0Submodule kummerGroundRepQ
        (isTameInertiaFrob_of_inertiaOp_eq_zero kummerGroundRepQ rfl) ≠ ⊥ ∧
      tameCohomologyH1Mk kummerGroundRepQ
        (isTameInertiaFrob_of_inertiaOp_eq_zero kummerGroundRepQ rfl)
        ⟨kummerGroundCocycleQ,
          (mem_tameCocycleSubmodule_iff kummerGroundRepQ _).mpr kummerGroundCocycleQ_isTame⟩ ∉
        LinearMap.range (unramifiedInflationMap kummerGroundRepQ
          (isTameInertiaFrob_of_inertiaOp_eq_zero kummerGroundRepQ rfl)
          (by norm_num [kummerGroundRepQ])) := by
  have hh0 := localH0Submodule_eq_bot_of_ker_eq_bot kummerGroundRepQ
    (ker_upperTriShiftQ_eq_bot 5 5 1 2 1 0 (by norm_num) (by norm_num))
  have hdual : tateDualH0Submodule kummerGroundRepQ
      (isTameInertiaFrob_of_inertiaOp_eq_zero kummerGroundRepQ rfl) ≠ ⊥ := fun hbot ↦ by
    have hker := (ker_frobSubQv_bot_iff_tateDualH0_bot kummerGroundRepQ rfl).mpr hbot
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈
        LinearMap.ker (inertiaFrobShift kummerGroundRepQ kummerGroundRepQ.qv) :=
      LinearMap.mem_ker.mpr
        (kummerGroundCocycleQ_isTame.trans (by simp [kummerGroundRepQ, kummerGroundCocycleQ]))
    rw [hker, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    norm_num at h0
  refine ⟨hh0, hdual, fun hmem ↦ ?_⟩
  rw [mem_range_unramifiedInflation_iff] at hmem
  obtain ⟨y, hy⟩ := (inertiaCoinvariantsMk_eq_zero_iff kummerGroundRepQ _).mp
    (congrArg Subtype.val hmem)
  have h0 : (0 : ℚ) = 1 := by simpa [kummerGroundRepQ, kummerGroundCocycleQ] using congrFun hy 0
  norm_num at h0

/-- Closed ramified block GMA extension over `ℚ` at `q_v = 5` with `N₁₂ ≠ 0`. -/
def ramifiedBlockGroundQ : BlockExt1fHom ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  ⟨5, Matrix.toLin' (Matrix.of ![![10, 1], ![0, 3]]),
    diagLinearEquiv 2 7 (1 / 2) (1 / 7) (by norm_num) (by norm_num), 0, 0, 0,
    Matrix.toLin' (Matrix.of ![![1, 0], ![0, 0]])⟩
/-- Tame block commutation `Φ_ext N_ext = 5 N_ext Φ_ext` for `ramifiedBlockGroundQ`. -/
theorem ramifiedBlockGroundQ_totalTame :
    IsTameInertiaFrob (blockTotalModule ramifiedBlockGroundQ) := by
  rw [isTame_blockTotal_iff_cocycle ramifiedBlockGroundQ
    (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
    (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl), IsTameCocycle]
  apply LinearMap.ext fun v ↦ funext fun i ↦ ?_
  fin_cases i
  · simp [homAdjointModule, blockExt1fCocycle, ramifiedBlockGroundQ, diagLinearEquiv,
      Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · simp [homAdjointModule, blockExt1fCocycle, ramifiedBlockGroundQ, diagLinearEquiv,
      Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]

/-- Sharpness (c): a tame block GMA extension with `N₁₂ ≠ 0` escapes `H¹_f(E_v, Hom(V₂, V₁))`. -/
theorem sharpness_ext1f_nonzero_offdiag_escapes_ur :
    ramifiedBlockGroundQ.inertiaUpper ≠ 0 ∧
      blockExt1fClass ramifiedBlockGroundQ
        (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
        (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
        ramifiedBlockGroundQ_totalTame ∉
        LinearMap.range (unramifiedInflationMap (homAdjointModule ramifiedBlockGroundQ)
          (isTame_homAdjointModule ramifiedBlockGroundQ
            (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl)
            (isTameInertiaFrob_of_inertiaOp_eq_zero _ rfl))
          (by norm_num [homAdjointModule, ramifiedBlockGroundQ])) := by
  have hne : ramifiedBlockGroundQ.inertiaUpper ≠ 0 := fun h0 ↦ by
    have hval := congrFun (LinearMap.congr_fun h0 ![1, 0]) 0
    simp [ramifiedBlockGroundQ, Matrix.toLin'_apply] at hval
  refine ⟨hne, fun hmem ↦ hne ?_⟩
  rw [mem_range_unramifiedInflation_iff] at hmem
  obtain ⟨X, hX⟩ := (inertiaCoinvariantsMk_eq_zero_iff _ _).mp (congrArg Subtype.val hmem)
  have hzero : (homAdjointModule ramifiedBlockGroundQ).inertiaOp X = 0 := by
    apply LinearMap.ext fun y ↦ funext fun i ↦ ?_
    simp [homAdjointModule, ramifiedBlockGroundQ]
  exact hX.symm.trans hzero

/-- Characteristic-zero lift at `q_v = 6` with Frobenius `[[6, 1], [0, 3]]` and `N_v = 0`. -/
def tamagawaLiftRepQ : InertiaFrobModule ℚ (Fin 2 → ℚ) :=
  ⟨6, Matrix.toLin' (Matrix.of ![![6, 1], ![0, 3]]), 0⟩
/-- Modulo-`5` reduction of `tamagawaLiftRepQ` at `q_v = 6 ≡ 1 (mod 5)`. -/
def tamagawaJumpRepMod5 : InertiaFrobModule (ZMod 5) (Fin 2 → ZMod 5) :=
  ⟨6, Matrix.toLin' (Matrix.of ![![6, 1], ![0, 3]]), 0⟩
/-- Sharpness (d): `H¹_f = 0` over `ℚ`, whereas modulo `5` (`det(φ_v - 1) = 0`), `|H¹_f| > 1`. -/
theorem sharpness_ext1f_tamagawa_mod_p_jump :
    Subsingleton (blochKatoH1f tamagawaLiftRepQ
      (isTameInertiaFrob_of_inertiaOp_eq_zero tamagawaLiftRepQ rfl)
      (by norm_num [tamagawaLiftRepQ])) ∧
      LinearMap.det (inertiaFrobShift tamagawaJumpRepMod5 1) = 0 ∧
      1 < Nat.card (blochKatoH1f tamagawaJumpRepMod5
        (isTameInertiaFrob_of_inertiaOp_eq_zero tamagawaJumpRepMod5 rfl)
        (show IsUnit tamagawaJumpRepMod5.qv from ⟨1, by decide⟩)) := by
  have hQ : Subsingleton (blochKatoH1f tamagawaLiftRepQ
      (isTameInertiaFrob_of_inertiaOp_eq_zero tamagawaLiftRepQ rfl)
      (by norm_num [tamagawaLiftRepQ])) :=
    (subsingleton_blochKatoH1f_iff_h0_eq_bot tamagawaLiftRepQ _ _).mpr
      (localH0Submodule_eq_bot_of_ker_eq_bot tamagawaLiftRepQ
        (ker_upperTriShiftQ_eq_bot 6 6 1 3 1 0 (by norm_num) (by norm_num)))
  have hshift : inertiaFrobShift tamagawaJumpRepMod5 1 =
      Matrix.toLin' (Matrix.of ![![(5 : ZMod 5), 1], ![0, 2]]) := by
    apply LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i
    · simp [tamagawaJumpRepMod5, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [tamagawaJumpRepMod5, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
  have hdet : LinearMap.det (inertiaFrobShift tamagawaJumpRepMod5 1) = 0 := by
    rw [hshift, LinearMap.det_toLin', Matrix.det_fin_two_of]
    decide
  have hmem : (![1, 0] : Fin 2 → ZMod 5) ∈ localH0Submodule tamagawaJumpRepMod5 := by
    rw [mem_localH0Submodule_iff]
    refine ⟨funext fun i ↦ ?_, rfl⟩
    fin_cases i
    · simp [tamagawaJumpRepMod5, Matrix.toLin'_apply, show (6 : ZMod 5) = 1 by decide]
    · simp [tamagawaJumpRepMod5, Matrix.toLin'_apply]
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have hnt : Nontrivial (localH0Submodule tamagawaJumpRepMod5) :=
    ⟨0, ⟨![1, 0], hmem⟩, fun heq ↦ h01 (congrFun (congrArg Subtype.val heq) 0)⟩
  refine ⟨hQ, hdet, ?_⟩
  rw [natCard_blochKatoH1f_eq_localH0]
  exact @Finite.one_lt_card (localH0Submodule tamagawaJumpRepMod5) _ hnt
end GroundRealizationsAndSharpness

end NumberTheory.GaloisDeformation.InertiaTrivExt1f
