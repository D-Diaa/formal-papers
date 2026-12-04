module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Bounded Inhomogeneous Cochains, Bounded Group Cohomology, and Gromov Seminorms

Bounded group cohomology in arbitrary degree `n ≥ 0` for isometric `k`-linear representations on
normed modules, with its Gromov quotient seminorm, low-degree identifications, and functoriality.

## Main declarations

* `Representation.IsIsometric`, `Representation.intUnitsSignRep`,
  `Representation.multiplicativeIntTwoPowRep`: isometric representations and separation witnesses.
* `groupCohomology.BoundedCochain`, `groupCohomology.BoundedCochain.ofBound`,
  `groupCohomology.boundedD`, `groupCohomology.boundedDCLM`: bounded cochains and differentials.
* `groupCohomology.boundedCocycles`, `groupCohomology.boundedCoboundaries`,
  `groupCohomology.boundedCoboundariesInCocycles`, `groupCohomology.BoundedCohomology`,
  `groupCohomology.boundedCohomologyπ`, `groupCohomology.gromovSeminorm`: cohomology and seminorm.
* `groupCohomology.boundedH0LinearEquiv`, `groupCohomology.boundedCocycles_one_trivial_eq_bot`,
  `groupCohomology.boundedCochainMap`, `groupCohomology.boundedCohomologyMap`: degrees `0`/`1` and
  functoriality.
-/

@[expose] public section

open scoped lp ENNReal

namespace Representation

section IsIsometric

variable {k G V : Type*} [Semiring k] [Monoid G] [SeminormedAddCommGroup V] [Module k V]

/-- A `k`-linear monoid representation `ρ : Representation k G V` on a seminormed `k`-module `V` is
isometric if every `ρ g` preserves the seminorm of every vector in `V`. -/
class IsIsometric (ρ : Representation k G V) : Prop where
  /-- Every group or monoid element acts norm-preservingly on `V`. -/
  norm_apply (g : G) (v : V) : ‖ρ g v‖ = ‖v‖

/-- Characterization of `Representation.IsIsometric` by pointwise norm preservation. -/
@[simp, grind =] theorem isIsometric_iff {ρ : Representation k G V} :
    ρ.IsIsometric ↔ ∀ (g : G) (v : V), ‖ρ g v‖ = ‖v‖ := ⟨fun h ↦ h.norm_apply, fun h ↦ ⟨h⟩⟩

/-- Pointwise norm preservation `‖ρ g v‖ = ‖v‖` for an isometric representation `ρ`. -/
@[simp]
theorem IsIsometric.norm_apply_eq (ρ : Representation k G V) [ρ.IsIsometric] (g : G) (v : V) :
    ‖ρ g v‖ = ‖v‖ := IsIsometric.norm_apply g v

/-- Every trivial representation acts isometrically. -/
instance instIsIsometricOfIsTrivial (ρ : Representation k G V) [ρ.IsTrivial] : ρ.IsIsometric where
  norm_apply g v := by rw [ρ.isTrivial_apply g v]

/-- Pulling back an isometric representation along a monoid homomorphism preserves isometry. -/
instance instIsIsometricComp {H : Type*} [Monoid H] (ρ : Representation k G V) [ρ.IsIsometric]
    (θ : H →* G) : IsIsometric (ρ.comp θ) where
  norm_apply h v := IsIsometric.norm_apply (θ h) v

end IsIsometric

section IsometricWitnesses

/-- The sign representation of `ℤˣ = {±1}` on `ℝ` sending `u` to `(u : ℤ) • id`. -/
def intUnitsSignRep : Representation ℝ ℤˣ ℝ where
  toFun u := (u : ℤ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_smul]

/-- Definitional unfolding of `intUnitsSignRep`. -/
theorem intUnitsSignRep_def (u : ℤˣ) : intUnitsSignRep u = (u : ℤ) • LinearMap.id := rfl

/-- Evaluation of `intUnitsSignRep u` on `x : ℝ`. -/
@[simp, grind =] theorem intUnitsSignRep_apply (u : ℤˣ) (x : ℝ) :
    intUnitsSignRep u x = (u : ℤ) • x := rfl

/-- The sign representation of `ℤˣ` on `ℝ` is isometric. -/
instance instIsIsometricIntUnitsSignRep : intUnitsSignRep.IsIsometric where
  norm_apply u x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [intUnitsSignRep]

/-- The sign representation of `ℤˣ` on `ℝ` is non-trivial (`-1` maps `1` to `-1`). -/
theorem not_isTrivial_intUnitsSignRep : ¬ intUnitsSignRep.IsTrivial := fun h ↦ by
  have h1 := intUnitsSignRep.isTrivial_apply (-1 : ℤˣ) (1 : ℝ)
  norm_num [intUnitsSignRep] at h1

/-- Non-vacuity witness: a non-trivial isometric real representation of `ℤˣ` on `ℝ`. -/
theorem exists_isIsometric_and_not_isTrivial :
    ∃ ρ : Representation ℝ ℤˣ ℝ, ρ.IsIsometric ∧ ¬ ρ.IsTrivial :=
  ⟨intUnitsSignRep, inferInstance, not_isTrivial_intUnitsSignRep⟩

/-- The dyadic scaling representation of `Multiplicative ℤ` on `ℝ` sending `ofAdd m` to `2 ^ m`. -/
noncomputable def multiplicativeIntTwoPowRep : Representation ℝ (Multiplicative ℤ) ℝ where
  toFun g := ((2 : ℝ) ^ Multiplicative.toAdd g) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by
    ext
    change (2 : ℝ) ^ Multiplicative.toAdd (g * h) * 1 =
      (2 : ℝ) ^ Multiplicative.toAdd g * ((2 : ℝ) ^ Multiplicative.toAdd h * 1)
    rw [toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring

/-- Definitional unfolding of `multiplicativeIntTwoPowRep`. -/
theorem multiplicativeIntTwoPowRep_def (g : Multiplicative ℤ) :
    multiplicativeIntTwoPowRep g = ((2 : ℝ) ^ Multiplicative.toAdd g) • LinearMap.id := rfl

/-- Evaluation of `multiplicativeIntTwoPowRep g` on `x : ℝ`. -/
@[simp, grind =] theorem multiplicativeIntTwoPowRep_apply (g : Multiplicative ℤ) (x : ℝ) :
    multiplicativeIntTwoPowRep g x = (2 : ℝ) ^ Multiplicative.toAdd g * x := rfl

/-- The dyadic scaling representation of `Multiplicative ℤ` on `ℝ` is not isometric. -/
theorem not_isIsometric_multiplicativeIntTwoPowRep : ¬ multiplicativeIntTwoPowRep.IsIsometric :=
  fun h ↦ by
    have h1 := h.norm_apply (Multiplicative.ofAdd (1 : ℤ)) (1 : ℝ)
    norm_num [multiplicativeIntTwoPowRep] at h1

/-- Non-tautology witness: a real group representation on `ℝ` that is not isometric. -/
theorem exists_not_isIsometric : ∃ ρ : Representation ℝ (Multiplicative ℤ) ℝ, ¬ ρ.IsIsometric :=
  ⟨multiplicativeIntTwoPowRep, not_isIsometric_multiplicativeIntTwoPowRep⟩

end IsometricWitnesses

end Representation

namespace groupCohomology

/-- Bounded inhomogeneous `n`-cochains `C_b^n(G; V) := ℓ^∞(Fin n → G, V)` with the sup norm. -/
abbrev BoundedCochain (G V : Type*) [NormedAddCommGroup V] (n : ℕ) : Type _ := ℓ^∞(Fin n → G, V)

section BoundedCochains

variable {G V : Type*} [NormedAddCommGroup V]

/-- Construct a bounded inhomogeneous `n`-cochain from `f : (Fin n → G) → V` and `∀ g, ‖f g‖ ≤ C`
(`0 ≤ C`). -/
def BoundedCochain.ofBound {n : ℕ} (f : (Fin n → G) → V) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ g, ‖f g‖ ≤ C) : ℓ^∞(Fin n → G, V) :=
  ⟨f, memℓp_infty ⟨max C 0, by rintro _ ⟨g, rfl⟩; rw [max_eq_left hC]; exact hf g⟩⟩

/-- Definitional unfolding of `BoundedCochain.ofBound`. -/
theorem BoundedCochain.ofBound_def {n : ℕ} (f : (Fin n → G) → V) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ g, ‖f g‖ ≤ C) : BoundedCochain.ofBound f C hC hf =
      ⟨f, memℓp_infty ⟨max C 0, by rintro _ ⟨g, rfl⟩; rw [max_eq_left hC]; exact hf g⟩⟩ := rfl

/-- Pointwise evaluation of `BoundedCochain.ofBound f C hC hf` at `g`. -/
@[simp, grind =] theorem BoundedCochain.ofBound_apply {n : ℕ} (f : (Fin n → G) → V) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ g, ‖f g‖ ≤ C) (g : Fin n → G) :
    BoundedCochain.ofBound f C hC hf g = f g := rfl

/-- The underlying function of `BoundedCochain.ofBound f C hC hf` is `f`. -/
@[simp] theorem BoundedCochain.coe_ofBound {n : ℕ} (f : (Fin n → G) → V) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ g, ‖f g‖ ≤ C) : (BoundedCochain.ofBound f C hC hf : (Fin n → G) → V) = f := rfl

/-- The supremum norm of `BoundedCochain.ofBound f C hC hf` is bounded above by `C`. -/
theorem BoundedCochain.norm_ofBound_le {n : ℕ} (f : (Fin n → G) → V) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ g, ‖f g‖ ≤ C) : ‖BoundedCochain.ofBound f C hC hf‖ ≤ C := lp.norm_le_of_forall_le hC hf

end BoundedCochains

private lemma norm_neg_one_pow_smul {k V : Type*} [Ring k] [SeminormedAddCommGroup V] [Module k V]
    (m : ℕ) (w : V) : ‖(-1 : k) ^ m • w‖ = ‖w‖ := by
  induction m with
  | zero => rw [pow_zero, one_smul]
  | succ m ih => rw [pow_succ', mul_smul, neg_one_smul, norm_neg, ih]

private lemma norm_boundedDFun_le {k G V : Type*} [CommRing k] [Monoid G]
    [NormedAddCommGroup V] [Module k V] (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) (g : Fin (n + 1) → G) :
    ‖ρ (g 0) (c (fun i ↦ g i.succ)) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • c (Fin.contractNth j (· * ·) g)‖ ≤
      (n + 2 : ℝ) * ‖c‖ := by
  have h0 : ‖ρ (g 0) (c (fun i ↦ g i.succ))‖ ≤ ‖c‖ := by
    rw [Representation.IsIsometric.norm_apply]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero c _
  have hs : ‖∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • c (Fin.contractNth j (· * ·) g)‖ ≤
      ∑ _j : Fin (n + 1), ‖c‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [norm_neg_one_pow_smul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero c _
  refine (norm_add_le _ _).trans ((add_le_add h0 hs).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]; ring

section BoundedDifferential

variable {k G V : Type*} [NormedCommRing k] [Monoid G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- The bounded inhomogeneous coboundary operator `d_b^n : C_b^n(G; V) →ₗ[k] C_b^{n+1}(G; V)`
associated to an isometric `k`-linear representation `ρ` of `G` on `V`. -/
noncomputable def boundedD (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    ℓ^∞(Fin n → G, V) →ₗ[k] ℓ^∞(Fin (n + 1) → G, V) where
  toFun c := BoundedCochain.ofBound
    (fun g ↦ ρ (g 0) (c (fun i ↦ g i.succ)) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • c (Fin.contractNth j (· * ·) g))
    ((n + 2 : ℝ) * ‖c‖) (mul_nonneg (by positivity) (norm_nonneg c))
    (by exact norm_boundedDFun_le ρ n c)
  map_add' c₁ c₂ := by ext g; simp only [BoundedCochain.ofBound_apply, lp.coeFn_add, Pi.add_apply,
    map_add, smul_add, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r c := by ext g; simp only [BoundedCochain.ofBound_apply, RingHom.id_apply,
    lp.coeFn_smul, Pi.smul_apply, map_smul, smul_add, Finset.smul_sum, smul_comm r]

/-- Definitional unfolding of the underlying function of `boundedD ρ n c`. -/
theorem boundedD_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    (boundedD ρ n c : (Fin (n + 1) → G) → V) = fun g ↦ ρ (g 0) (c (fun i ↦ g i.succ)) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • c (Fin.contractNth j (· * ·) g) := rfl

/-- Pointwise evaluation of the bounded inhomogeneous coboundary `boundedD ρ n c` at `g`. -/
@[simp, grind =] theorem boundedD_apply (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) (g : Fin (n + 1) → G) :
    boundedD ρ n c g = ρ (g 0) (c (fun i ↦ g i.succ)) +
      ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • c (Fin.contractNth j (· * ·) g) := rfl

/-- Evaluation of `boundedD` in degree `0`: `(d_b^0 c)(g) = ρ(g_0)(c(![])) - c(![])`. -/
theorem boundedD_zero_apply (ρ : Representation k G V) [ρ.IsIsometric]
    (c : ℓ^∞(Fin 0 → G, V)) (g : Fin 1 → G) : boundedD ρ 0 c g = ρ (g 0) (c ![]) - c ![] := by
  rw [boundedD_apply, Fin.sum_univ_one]
  have h1 : (fun i : Fin 0 ↦ g i.succ) = ![] := Subsingleton.elim _ _
  have h2 : Fin.contractNth (0 : Fin 1) (· * ·) g = ![] := Subsingleton.elim _ _
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, h1, h2, sub_eq_add_neg]

/-- Evaluation of `boundedD` in degree `1`: `(d_b^1 c)(g_0, g_1) = ρ(g_0)(c(g_1)) - c(g_0 g_1) +
c(g_0)`. -/
theorem boundedD_one_apply (ρ : Representation k G V) [ρ.IsIsometric]
    (c : ℓ^∞(Fin 1 → G, V)) (g : Fin 2 → G) :
    boundedD ρ 1 c g = ρ (g 0) (c ![g 1]) - c ![g 0 * g 1] + c ![g 0] := by
  rw [boundedD_apply, Fin.sum_univ_two]
  have h0 : (fun i : Fin 1 ↦ g i.succ) = ![g 1] := by ext i; fin_cases i; rfl
  have hc0 : Fin.contractNth (0 : Fin 2) (· * ·) g = ![g 0 * g 1] := by ext i; fin_cases i; rfl
  have hc1 : Fin.contractNth (1 : Fin 2) (· * ·) g = ![g 0] := by ext i; fin_cases i; rfl
  rw [h0, hc0, hc1]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, Fin.val_one, Nat.reduceAdd,
    even_two, Even.neg_pow, one_pow, one_smul]; abel

/-- Evaluation of `boundedD` in degree `2`: `(d_b^2 c)(g_0, g_1, g_2) = ρ(g_0)(c(g_1, g_2)) - c(g_0
g_1, g_2) + c(g_0, g_1 g_2) - c(g_0, g_1)`. -/
theorem boundedD_two_apply (ρ : Representation k G V) [ρ.IsIsometric]
    (c : ℓ^∞(Fin 2 → G, V)) (g : Fin 3 → G) :
    boundedD ρ 2 c g = ρ (g 0) (c ![g 1, g 2]) - c ![g 0 * g 1, g 2] +
      c ![g 0, g 1 * g 2] - c ![g 0, g 1] := by
  rw [boundedD_apply, Fin.sum_univ_three]
  have h0 : (fun i : Fin 2 ↦ g i.succ) = ![g 1, g 2] := by ext i; fin_cases i <;> rfl
  have hc0 : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] := by ext i; fin_cases i <;> rfl
  have hc1 : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] := by ext i; fin_cases i <;> rfl
  have hc2 : Fin.contractNth 2 (· * ·) g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
  rw [h0, hc0, hc1, hc2]
  have hp3 : (-1 : k) ^ 3 = -1 := by ring
  simp only [Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd,
    even_two, Even.neg_pow, one_pow, one_smul, Fin.val_two, hp3, neg_one_smul]; abel

/-- Operator-norm bound `‖d_b^n c‖_∞ ≤ (n + 2) ‖c‖_∞`. -/
theorem norm_boundedD_le (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) : ‖boundedD ρ n c‖ ≤ (n + 2 : ℝ) * ‖c‖ := by
  exact BoundedCochain.norm_ofBound_le _ _ (mul_nonneg (by positivity) (norm_nonneg c))
    (norm_boundedDFun_le ρ n c)

/-- The bounded inhomogeneous coboundary operator bundled as `C_b^n(G; V) →L[k] C_b^{n+1}(G; V)`. -/
noncomputable def boundedDCLM (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    ℓ^∞(Fin n → G, V) →L[k] ℓ^∞(Fin (n + 1) → G, V) :=
  (boundedD ρ n).mkContinuous (n + 2 : ℝ) (norm_boundedD_le ρ n)

/-- Definitional unfolding of `boundedDCLM`. -/
theorem boundedDCLM_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedDCLM ρ n = (boundedD ρ n).mkContinuous (n + 2 : ℝ) (norm_boundedD_le ρ n) := rfl

/-- The underlying `k`-linear map of `boundedDCLM ρ n` is `boundedD ρ n`. -/
@[simp] theorem coe_boundedDCLM (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    (boundedDCLM ρ n : ℓ^∞(Fin n → G, V) →ₗ[k] ℓ^∞(Fin (n + 1) → G, V)) = boundedD ρ n := rfl

/-- Evaluation of `boundedDCLM ρ n` agrees with `boundedD ρ n`. -/
@[simp, grind =] theorem boundedDCLM_apply (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) : boundedDCLM ρ n c = boundedD ρ n c := rfl

end BoundedDifferential

section ComplexAndCohomology

universe u v w

/-- On same-universe carriers, forgetting the `ℓ^∞` bound identifies `boundedD ρ n` with Mathlib's
ordinary inhomogeneous coboundary operator `(inhomogeneousCochains.d (Rep.of ρ) n).hom`. -/
theorem coe_boundedD_eq_inhomogeneousCochains_d {k G V : Type u} [NormedCommRing k] [Group G]
    [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    (boundedD ρ n c : (Fin (n + 1) → G) → V) =
      (inhomogeneousCochains.d (Rep.of ρ) n).hom (c : (Fin n → G) → V) := by ext g; rfl

private lemma rawInhomogeneousD_comp_eq_zero {k : Type u} {G : Type v} {V : Type w}
    [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) (c : (Fin n → G) → V) (g : Fin (n + 2) → G) :
    let d : ∀ m, ((Fin m → G) → V) → (Fin (m + 1) → G) → V := fun m f x ↦
      ρ (x 0) (f (fun i ↦ x i.succ)) +
        ∑ j : Fin (m + 1), (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) x)
    d (n + 1) (d n c) g = 0 := by
  intro d
  let k' := ULift.{max v w, u} k
  let G' := ULift.{max u w, v} G
  let V' := ULift.{max u v, w} V
  let ρ' : Representation k' G' V' :=
    { toFun x := { toFun v := ULift.up (ρ x.down v.down)
                   map_add' a b := by ext; exact map_add (ρ x.down) a.down b.down
                   map_smul' r a := by ext; exact map_smul (ρ x.down) r.down a.down }
      map_one' := by ext v; exact congr($ρ.map_one v.down)
      map_mul' x y := by ext v; exact congr($(ρ.map_mul x.down y.down) v.down) }
  let A' : Rep.{max u v w} k' G' := Rep.of ρ'
  have hd : ∀ (m : ℕ) (f : (Fin m → G) → V) (y : Fin (m + 1) → G'),
      (inhomogeneousCochains.d A' m).hom (fun z ↦ ULift.up (f (fun i ↦ (z i).down))) y =
        ULift.up (d m f (fun i ↦ (y i).down)) := by
    intro m f y; ext
    have hdown_sum : ∀ (ι : Type) (s : Finset ι) (φ : ι → V'),
        (∑ j ∈ s, φ j).down = ∑ j ∈ s, (φ j).down :=
      fun _ s φ ↦ map_sum (ULift.moduleEquiv : V' ≃ₗ[k] V) φ s
    change (ρ (y 0).down (f fun i ↦ (y i.succ).down) + _) = _
    rw [hdown_sum]; dsimp [d]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : ∀ m : ℕ, ((-1 : k') ^ m).down = (-1 : k) ^ m := fun m ↦ by
      induction m with
      | zero => rfl
      | succ t ih => rw [pow_succ, pow_succ]; exact congr_arg (· * (-1 : k)) ih
    change ((-1 : k') ^ ((j : ℕ) + 1)).down •
        f (fun i ↦ (Fin.contractNth j (· * ·) y i).down) = _
    rw [hpow]; congr 2
    exact Fin.comp_contractNth (· * ·) (· * ·) (fun _ _ ↦ rfl) j y
  have h0 := groupCohomology.inhomogeneousCochains.d_comp_d n A'
  let c' : (Fin n → G') → A' := fun z ↦ ULift.up (c (fun i ↦ (z i).down))
  have h1 : (inhomogeneousCochains.d A' (n + 1)).hom ((inhomogeneousCochains.d A' n).hom c')
      (fun i ↦ ULift.up (g i)) = 0 :=
    congr_fun (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h0) c') (fun i ↦ ULift.up (g i))
  have h2 : (inhomogeneousCochains.d A' n).hom c' =
      fun y ↦ ULift.up (d n c (fun i ↦ (y i).down)) := funext (hd n c)
  rw [h2, hd (n + 1) (d n c)] at h1
  exact congr_arg ULift.down h1

/-- Pointwise cochain complex identity `d_b^{n+1}(d_b^n c) = 0` across arbitrary universes. -/
@[simp] theorem boundedD_boundedD_apply {k : Type u} {G : Type v} {V : Type w}
    [NormedCommRing k] [Group G] [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    boundedD ρ (n + 1) (boundedD ρ n c) = 0 :=
  lp.ext (funext (rawInhomogeneousD_comp_eq_zero ρ n c))

/-- The bounded inhomogeneous differential squares to zero: `d_b^{n+1} ∘ d_b^n = 0`. -/
theorem boundedD_comp_boundedD {k : Type u} {G : Type v} {V : Type w}
    [NormedCommRing k] [Group G] [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    (boundedD ρ (n + 1)).comp (boundedD ρ n) = 0 := by ext c g; simp

section Submodules

variable {k G V : Type*} [NormedCommRing k] [Monoid G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- The `k`-submodule `Z_b^n(G; V) := ker(d_b^n) ⊆ C_b^n(G; V)` of bounded `n`-cocycles. -/
noncomputable def boundedCocycles (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    Submodule k ℓ^∞(Fin n → G, V) := LinearMap.ker (boundedD ρ n)

/-- Definitional unfolding of `boundedCocycles`. -/
theorem boundedCocycles_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCocycles ρ n = LinearMap.ker (boundedD ρ n) := rfl

/-- A bounded `n`-cochain `z` is a bounded `n`-cocycle iff `boundedD ρ n z = 0`. -/
@[simp, grind =] theorem mem_boundedCocycles_iff {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    {z : ℓ^∞(Fin n → G, V)} : z ∈ boundedCocycles ρ n ↔ boundedD ρ n z = 0 := Iff.rfl

/-- The `k`-submodule `B_b^n(G; V) ⊆ C_b^n(G; V)` of bounded `n`-coboundaries (`⊥` at `0` and
`range(d_b^{n-1})` at `n ≥ 1`). -/
noncomputable def boundedCoboundaries (ρ : Representation k G V) [ρ.IsIsometric] :
    (n : ℕ) → Submodule k ℓ^∞(Fin n → G, V)
  | 0 => ⊥
  | n + 1 => LinearMap.range (boundedD ρ n)

/-- In degree `0`, bounded coboundaries form the trivial submodule `⊥`. -/
@[simp] theorem boundedCoboundaries_zero (ρ : Representation k G V) [ρ.IsIsometric] :
    boundedCoboundaries ρ 0 = ⊥ := rfl

/-- In degree `n + 1`, bounded coboundaries equal `LinearMap.range (boundedD ρ n)`. -/
@[simp] theorem boundedCoboundaries_succ (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCoboundaries ρ (n + 1) = LinearMap.range (boundedD ρ n) := rfl

/-- Characterization of membership in `boundedCoboundaries ρ (n + 1)` by existence of a bounded
`n`-cochain primitive. -/
theorem mem_boundedCoboundaries_succ_iff {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    {b : ℓ^∞(Fin (n + 1) → G, V)} :
    b ∈ boundedCoboundaries ρ (n + 1) ↔ ∃ c : ℓ^∞(Fin n → G, V), boundedD ρ n c = b := Iff.rfl

/-- Pullback submodule `B_b^n(G; V) ⊆ Z_b^n(G; V)` inside bounded `n`-cocycles. -/
noncomputable def boundedCoboundariesInCocycles (ρ : Representation k G V) [ρ.IsIsometric]
    (n : ℕ) : Submodule k (boundedCocycles ρ n) :=
  (boundedCoboundaries ρ n).comap (boundedCocycles ρ n).subtype

/-- Definitional unfolding of `boundedCoboundariesInCocycles`. -/
theorem boundedCoboundariesInCocycles_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCoboundariesInCocycles ρ n =
      (boundedCoboundaries ρ n).comap (boundedCocycles ρ n).subtype := rfl

/-- Membership of a bounded `n`-cocycle `z` in `boundedCoboundariesInCocycles ρ n` is equivalent
to membership of its underlying cochain in `boundedCoboundaries ρ n`. -/
@[simp, grind =] theorem mem_boundedCoboundariesInCocycles_iff {ρ : Representation k G V}
    [ρ.IsIsometric] {n : ℕ} {z : boundedCocycles ρ n} :
    z ∈ boundedCoboundariesInCocycles ρ n ↔ (z : ℓ^∞(Fin n → G, V)) ∈ boundedCoboundaries ρ n :=
  Iff.rfl

/-- The `n`-th bounded group cohomology `k`-module `H_b^n(G; V) := Z_b^n(G; V) / B_b^n(G; V)`. -/
noncomputable abbrev BoundedCohomology (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    Type _ := boundedCocycles ρ n ⧸ boundedCoboundariesInCocycles ρ n

/-- The canonical quotient `k`-linear projection `π_b^n : Z_b^n(G; V) →ₗ[k] H_b^n(G; V)`. -/
noncomputable def boundedCohomologyπ (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCocycles ρ n →ₗ[k] BoundedCohomology ρ n :=
  Submodule.mkQ (boundedCoboundariesInCocycles ρ n)

/-- Definitional unfolding of `boundedCohomologyπ`. -/
theorem boundedCohomologyπ_def (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCohomologyπ ρ n = Submodule.mkQ (boundedCoboundariesInCocycles ρ n) := rfl

/-- Surjectivity of the quotient projection `π_b^n : Z_b^n(G; V) → H_b^n(G; V)`. -/
theorem boundedCohomologyπ_surjective (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    Function.Surjective (boundedCohomologyπ ρ n) :=
  Submodule.mkQ_surjective (boundedCoboundariesInCocycles ρ n)

/-- A bounded `n`-cocycle represents the zero class in `H_b^n(G; V)` iff its underlying cochain
lies in `boundedCoboundaries ρ n`. -/
@[simp, grind =] theorem boundedCohomologyπ_eq_zero_iff {ρ : Representation k G V} [ρ.IsIsometric]
    {n : ℕ} {z : boundedCocycles ρ n} :
    boundedCohomologyπ ρ n z = 0 ↔ (z : ℓ^∞(Fin n → G, V)) ∈ boundedCoboundaries ρ n :=
  Submodule.Quotient.mk_eq_zero (boundedCoboundariesInCocycles ρ n)

/-- Two bounded `n`-cocycles define the same class in `H_b^n(G; V)` iff their difference lies in
`boundedCoboundaries ρ n`. -/
theorem boundedCohomologyπ_eq_iff {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    {z w : boundedCocycles ρ n} :
    boundedCohomologyπ ρ n z = boundedCohomologyπ ρ n w ↔
      (z : ℓ^∞(Fin n → G, V)) - (w : ℓ^∞(Fin n → G, V)) ∈ boundedCoboundaries ρ n := by
  rw [← sub_eq_zero, ← map_sub, boundedCohomologyπ_eq_zero_iff, Submodule.coe_sub]

end Submodules

/-- Every bounded `n`-coboundary of a group representation is a bounded `n`-cocycle: `B_b^n(G; V) ≤
Z_b^n(G; V)`. -/
theorem boundedCoboundaries_le_boundedCocycles {k G V : Type*} [NormedCommRing k] [Group G]
    [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (ρ : Representation k G V) [ρ.IsIsometric] (n : ℕ) :
    boundedCoboundaries ρ n ≤ boundedCocycles ρ n := by
  cases n with
  | zero => exact bot_le
  | succ n => rintro _ ⟨c, rfl⟩; exact boundedD_boundedD_apply ρ n c

end ComplexAndCohomology

section MonoidGromov

variable {k G V : Type*} [NormedCommRing k] [Monoid G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- The set of supremum norms of cocycle representatives of `α : BoundedCohomology ρ n` is nonempty.
-/
theorem gromovSeminormSet_nonempty {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) :
    ((fun z : boundedCocycles ρ n ↦ ‖(z : ℓ^∞(Fin n → G, V))‖) ''
      (boundedCohomologyπ ρ n ⁻¹' {α})).Nonempty := by
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective ρ n α
  exact ⟨‖(z : ℓ^∞(Fin n → G, V))‖, z, rfl, rfl⟩

/-- The set of supremum norms of cocycle representatives of `α` is bounded below by `0`. -/
theorem gromovSeminormSet_bddBelow {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) :
    BddBelow ((fun z : boundedCocycles ρ n ↦ ‖(z : ℓ^∞(Fin n → G, V))‖) ''
      (boundedCohomologyπ ρ n ⁻¹' {α})) := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _⟩

/-- The canonical Gromov quotient seminorm on `H_b^n(G; V)`, defined as the infimum of `‖z‖_∞` over
all bounded `n`-cocycles `z` representing `α`. -/
noncomputable def gromovSeminorm {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) : ℝ :=
  sInf ((fun z : boundedCocycles ρ n ↦ ‖(z : ℓ^∞(Fin n → G, V))‖) ''
    (boundedCohomologyπ ρ n ⁻¹' {α}))

/-- Definitional unfolding of `gromovSeminorm`. -/
theorem gromovSeminorm_def {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) :
    gromovSeminorm α = sInf ((fun z : boundedCocycles ρ n ↦ ‖(z : ℓ^∞(Fin n → G, V))‖) ''
      (boundedCohomologyπ ρ n ⁻¹' {α})) := rfl

/-- The Gromov seminorm of any bounded cohomology class is nonnegative. -/
theorem gromovSeminorm_nonneg {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) : 0 ≤ gromovSeminorm α :=
  le_csInf (gromovSeminormSet_nonempty α) (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

/-- Every cocycle representative `z` bounds the Gromov seminorm of its class from above:
`‖π_b^n(z)‖_∞ ≤ ‖z‖_∞`. -/
theorem gromovSeminorm_le_norm {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (z : boundedCocycles ρ n) :
    gromovSeminorm (boundedCohomologyπ ρ n z) ≤ ‖(z : ℓ^∞(Fin n → G, V))‖ :=
  csInf_le (gromovSeminormSet_bddBelow _) ⟨z, rfl, rfl⟩

/-- Greatest-lower-bound characterization: `C ≤ ‖π_b^n(z)‖_∞` iff `C ≤ ‖w‖_∞` for all cocycles `w`
representing the same cohomology class. -/
theorem le_gromovSeminorm_iff {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    {z : boundedCocycles ρ n} {C : ℝ} :
    C ≤ gromovSeminorm (boundedCohomologyπ ρ n z) ↔
      ∀ w : boundedCocycles ρ n,
        boundedCohomologyπ ρ n w = boundedCohomologyπ ρ n z → C ≤ ‖(w : ℓ^∞(Fin n → G, V))‖ := by
  rw [gromovSeminorm_def,
    le_csInf_iff (gromovSeminormSet_bddBelow _) (gromovSeminormSet_nonempty _)]
  constructor
  · intro h w hw; exact h _ ⟨w, hw, rfl⟩
  · rintro h _ ⟨w, hw, rfl⟩; exact h w hw

/-- The Gromov seminorm of the zero cohomology class vanishes. -/
@[simp] theorem gromovSeminorm_zero {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ} :
    gromovSeminorm (0 : BoundedCohomology ρ n) = 0 :=
  le_antisymm (by simpa using gromovSeminorm_le_norm (0 : boundedCocycles ρ n))
    (gromovSeminorm_nonneg 0)

/-- Symmetry of the Gromov seminorm under negation: `‖-α‖_∞ = ‖α‖_∞`. -/
@[simp] theorem gromovSeminorm_neg {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α : BoundedCohomology ρ n) : gromovSeminorm (-α) = gromovSeminorm α := by
  have hle : ∀ β : BoundedCohomology ρ n, gromovSeminorm (-β) ≤ gromovSeminorm β := fun β ↦ by
    obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective ρ n β
    rw [← map_neg, le_gromovSeminorm_iff]; intro w hw
    have hw' : boundedCohomologyπ ρ n (-z) = boundedCohomologyπ ρ n (-w) := by
      rw [map_neg, map_neg, neg_inj]; exact hw.symm
    exact (hw' ▸ gromovSeminorm_le_norm (-w)).trans_eq (by simp)
  exact le_antisymm (hle α) (by simpa using hle (-α))

/-- Triangle inequality for the Gromov seminorm: `‖α + β‖_∞ ≤ ‖α‖_∞ + ‖β‖_∞`. -/
theorem gromovSeminorm_add_le {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (α β : BoundedCohomology ρ n) :
    gromovSeminorm (α + β) ≤ gromovSeminorm α + gromovSeminorm β := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨z₁, rfl, rfl⟩, hlt₁⟩ := (csInf_lt_iff (gromovSeminormSet_bddBelow α)
    (gromovSeminormSet_nonempty α)).mp (lt_add_of_pos_right (gromovSeminorm α) (half_pos hε))
  obtain ⟨_, ⟨z₂, rfl, rfl⟩, hlt₂⟩ := (csInf_lt_iff (gromovSeminormSet_bddBelow β)
    (gromovSeminormSet_nonempty β)).mp (lt_add_of_pos_right (gromovSeminorm β) (half_pos hε))
  rw [← map_add]
  exact ((gromovSeminorm_le_norm (z₁ + z₂)).trans (norm_add_le _ _)).trans_lt
    ((add_lt_add hlt₁ hlt₂).trans_eq (by ring))

/-- Factorized `ε`-approximation bound `B ≤ C * gromovSeminorm α` whenever every cocycle `z`
representing `α` satisfies `B ≤ C * ‖z‖_∞` (`0 ≤ C`). -/
private lemma gromovSeminorm_le_mul_of_forall_cocycle {k' G' V' : Type*} [NormedCommRing k']
    [Monoid G'] [NormedAddCommGroup V'] [Module k' V'] [IsBoundedSMul k' V']
    {ρ' : Representation k' G' V'} [ρ'.IsIsometric] {n : ℕ}
    {B C : ℝ} (hC : 0 ≤ C) (α : BoundedCohomology ρ' n)
    (hbound : ∀ z : boundedCocycles ρ' n,
      boundedCohomologyπ ρ' n z = α → B ≤ C * ‖(z : ℓ^∞(Fin n → G', V'))‖) :
    B ≤ C * gromovSeminorm α := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hden : 0 < C + 1 := by linarith
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (gromovSeminormSet_bddBelow α) (gromovSeminormSet_nonempty α)).mp
      (lt_add_of_pos_right (gromovSeminorm α) (div_pos hε hden))
  calc
    B ≤ C * ‖(z : ℓ^∞(Fin n → G', V'))‖ := hbound z hz
    _ ≤ C * (gromovSeminorm α + ε / (C + 1)) := mul_le_mul_of_nonneg_left hlt.le hC
    _ = C * gromovSeminorm α + C * (ε / (C + 1)) := mul_add _ _ _
    _ < C * gromovSeminorm α + (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = C * gromovSeminorm α + ε := by rw [mul_div_cancel₀ _ hden.ne']

/-- Scalar submultiplicativity of the Gromov seminorm over `k`: `‖r • α‖_∞ ≤ ‖r‖ * ‖α‖_∞`. -/
theorem gromovSeminorm_smul_le {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (r : k) (α : BoundedCohomology ρ n) :
    gromovSeminorm (r • α) ≤ ‖r‖ * gromovSeminorm α :=
  gromovSeminorm_le_mul_of_forall_cocycle (norm_nonneg r) α fun z hz ↦ by
    rw [← hz, ← map_smul]
    exact (gromovSeminorm_le_norm (r • z)).trans (norm_smul_le r (z : ℓ^∞(Fin n → G, V)))

end MonoidGromov

/-- Over `ℝ`, the Gromov seminorm is absolutely homogeneous: `‖c • α‖_∞ = |c| * ‖α‖_∞`. -/
theorem gromovSeminorm_smul_real {G V : Type*} [Monoid G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ρ : Representation ℝ G V} [ρ.IsIsometric] {n : ℕ}
    (c : ℝ) (α : BoundedCohomology ρ n) : gromovSeminorm (c • α) = |c| * gromovSeminorm α := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (by simpa [Real.norm_eq_abs] using gromovSeminorm_smul_le c α) ?_
    have hinv := gromovSeminorm_smul_le c⁻¹ (c • α)
    rw [inv_smul_smul₀ hc, Real.norm_eq_abs, abs_inv] at hinv
    have habs : 0 < |c| := abs_pos.mpr hc
    exact (mul_le_mul_of_nonneg_left hinv habs.le).trans_eq (mul_inv_cancel_left₀ habs.ne' _)

section ClosureGromov

variable {k G V : Type*} [NormedCommRing k] [Group G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- For a bounded `n`-cocycle `z`, `‖π_b^n(z)‖_∞ = 0` if and only if `z` lies in the metric closure
of `B_b^n(G; V)` inside `C_b^n(G; V)`. -/
theorem gromovSeminorm_eq_zero_iff_mem_closure {ρ : Representation k G V} [ρ.IsIsometric] {n : ℕ}
    (z : boundedCocycles ρ n) :
    gromovSeminorm (boundedCohomologyπ ρ n z) = 0 ↔
      (z : ℓ^∞(Fin n → G, V)) ∈ closure (boundedCoboundaries ρ n : Set ℓ^∞(Fin n → G, V)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h0 ε hε
    obtain ⟨_, ⟨w, hw, rfl⟩, hwε⟩ :=
      (csInf_lt_iff (gromovSeminormSet_bddBelow _) (gromovSeminormSet_nonempty _)).mp (h0 ▸ hε)
    refine ⟨(z : ℓ^∞(Fin n → G, V)) - (w : ℓ^∞(Fin n → G, V)),
      boundedCohomologyπ_eq_iff.mp hw.symm, ?_⟩
    simpa [dist_eq_norm] using hwε
  · intro hcl
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (gromovSeminorm_nonneg _)
    rw [zero_add]
    obtain ⟨b, hb, hdist⟩ := hcl ε hε
    let bZ : boundedCocycles ρ n := ⟨b, boundedCoboundaries_le_boundedCocycles ρ n hb⟩
    have hb0 : boundedCohomologyπ ρ n bZ = 0 := boundedCohomologyπ_eq_zero_iff.mpr hb
    have hπ : boundedCohomologyπ ρ n (z - bZ) = boundedCohomologyπ ρ n z := by
      rw [map_sub, hb0, sub_zero]
    exact (hπ ▸ gromovSeminorm_le_norm (z - bZ)).trans_lt (by simpa [bZ, dist_eq_norm] using hdist)

/-- For a bounded `n`-cocycle `z`, `‖π_b^n(z)‖_∞ = 0` iff `z` lies in the metric closure of
`boundedCoboundariesInCocycles ρ n` inside `boundedCocycles ρ n`. -/
theorem gromovSeminorm_eq_zero_iff_mem_closure_inCocycles {ρ : Representation k G V}
    [ρ.IsIsometric] {n : ℕ} (z : boundedCocycles ρ n) :
    gromovSeminorm (boundedCohomologyπ ρ n z) = 0 ↔
      z ∈ closure (boundedCoboundariesInCocycles ρ n : Set (boundedCocycles ρ n)) := by
  rw [gromovSeminorm_eq_zero_iff_mem_closure, Metric.mem_closure_iff, Metric.mem_closure_iff]
  exact ⟨fun h ε hε ↦ let ⟨b, hb, hd⟩ := h ε hε
      ⟨⟨b, boundedCoboundaries_le_boundedCocycles ρ n hb⟩, hb, hd⟩,
    fun h ε hε ↦ let ⟨w, hw, hd⟩ := h ε hε; ⟨(w : ℓ^∞(Fin n → G, V)), hw, hd⟩⟩

/-- The Gromov seminorm on `H_b^n(G; V)` is separated (`‖α‖_∞ = 0 → α = 0`) if and only if `B_b^n(G;
V)` is closed inside `Z_b^n(G; V)`. -/
theorem gromovSeminorm_eq_zero_imp_eq_zero_iff_isClosed {ρ : Representation k G V}
    [ρ.IsIsometric] {n : ℕ} :
    (∀ α : BoundedCohomology ρ n, gromovSeminorm α = 0 → α = 0) ↔
      IsClosed (boundedCoboundariesInCocycles ρ n : Set (boundedCocycles ρ n)) := by
  constructor
  · intro hsep; rw [← closure_subset_iff_isClosed]; intro z hz
    exact boundedCohomologyπ_eq_zero_iff.mp
      (hsep _ ((gromovSeminorm_eq_zero_iff_mem_closure_inCocycles z).mpr hz))
  · intro hclosed α h0; obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective ρ n α
    exact boundedCohomologyπ_eq_zero_iff.mpr
      (hclosed.closure_subset ((gromovSeminorm_eq_zero_iff_mem_closure_inCocycles z).mp h0))

end ClosureGromov

section DegreeZeroConst

variable {G V : Type*} [NormedAddCommGroup V]

/-- Constant `0`-cochain associated to a vector `v : V`. -/
noncomputable def boundedCochainZeroConst (v : V) : ℓ^∞(Fin 0 → G, V) :=
  BoundedCochain.ofBound (fun _ ↦ v) ‖v‖ (norm_nonneg v) (fun _ ↦ le_rfl)

/-- Pointwise evaluation of the constant `0`-cochain `boundedCochainZeroConst v`. -/
@[simp, grind =] theorem boundedCochainZeroConst_apply (v : V) (g : Fin 0 → G) :
    boundedCochainZeroConst (G := G) v g = v := rfl

/-- The supremum norm of a bounded `0`-cochain `c` equals the norm of `c ![]`. -/
@[simp] theorem norm_boundedCochain_zero_eq (c : ℓ^∞(Fin 0 → G, V)) : ‖c‖ = ‖c ![]‖ := le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg (c ![])) fun g ↦ by rw [Subsingleton.elim g ![]])
    (lp.norm_apply_le_norm ENNReal.top_ne_zero c ![])

/-- The supremum norm of `boundedCochainZeroConst v` equals `‖v‖`. -/
theorem norm_boundedCochainZeroConst (v : V) : ‖boundedCochainZeroConst (G := G) v‖ = ‖v‖ := by
  simp

end DegreeZeroConst

section DegreeZero

variable {k G V : Type*} [NormedCommRing k] [Group G]
  [NormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- A bounded `0`-cochain `c` is a `0`-cocycle if and only if `c ![]` lies in `ρ.invariants`. -/
theorem mem_boundedCocycles_zero_iff {ρ : Representation k G V} [ρ.IsIsometric]
    {c : ℓ^∞(Fin 0 → G, V)} : c ∈ boundedCocycles ρ 0 ↔ c ![] ∈ ρ.invariants := by
  rw [mem_boundedCocycles_iff, lp.ext_iff, funext_iff]
  simp only [lp.coeFn_zero, Pi.zero_apply, boundedD_zero_apply, sub_eq_zero,
    Representation.mem_invariants]
  exact ⟨fun h g ↦ h ![g], fun h g ↦ h (g 0)⟩

/-- Canonical `k`-linear equivalence `Z_b^0(G; V) ≃ₗ[k] V^G` evaluating at `![]`. -/
noncomputable def boundedCocyclesZeroLinearEquiv (ρ : Representation k G V) [ρ.IsIsometric] :
    boundedCocycles ρ 0 ≃ₗ[k] ρ.invariants where
  toFun z := ⟨(z : ℓ^∞(Fin 0 → G, V)) ![], mem_boundedCocycles_zero_iff.mp z.2⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun v := ⟨boundedCochainZeroConst (G := G) (v : V), mem_boundedCocycles_zero_iff.mpr v.2⟩
  left_inv z := by ext g; rw [Subsingleton.elim g ![]]; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `boundedCocyclesZeroLinearEquiv ρ` coerced to `V` is evaluation at `![]`. -/
@[simp, grind =] theorem coe_boundedCocyclesZeroLinearEquiv_apply (ρ : Representation k G V)
    [ρ.IsIsometric] (z : boundedCocycles ρ 0) :
    (boundedCocyclesZeroLinearEquiv ρ z : V) = (z : ℓ^∞(Fin 0 → G, V)) ![] := rfl

/-- Evaluation of the inverse of `boundedCocyclesZeroLinearEquiv ρ` produces the constant
`0`-cochain valued at `v`. -/
@[simp, grind =] theorem coe_boundedCocyclesZeroLinearEquiv_symm_apply (ρ : Representation k G V)
    [ρ.IsIsometric] (v : ρ.invariants) (g : Fin 0 → G) :
    ((boundedCocyclesZeroLinearEquiv ρ).symm v : ℓ^∞(Fin 0 → G, V)) g = (v : V) := rfl

/-- In degree `0`, the coboundary submodule inside `Z_b^0(G; V)` is `⊥`. -/
@[simp] theorem boundedCoboundariesInCocycles_zero_eq_bot
    (ρ : Representation k G V) [ρ.IsIsometric] : boundedCoboundariesInCocycles ρ 0 = ⊥ := by
  rw [eq_bot_iff]; intro z hz
  rw [mem_boundedCoboundariesInCocycles_iff, boundedCoboundaries_zero, Submodule.mem_bot] at hz
  exact Subtype.ext hz

/-- Canonical `k`-linear equivalence `H_b^0(G; V) ≃ₗ[k] V^G` induced by evaluation at `![]`. -/
noncomputable def boundedH0LinearEquiv (ρ : Representation k G V) [ρ.IsIsometric] :
    BoundedCohomology ρ 0 ≃ₗ[k] ρ.invariants :=
  (Submodule.quotEquivOfEqBot (boundedCoboundariesInCocycles ρ 0)
    (boundedCoboundariesInCocycles_zero_eq_bot ρ)).trans (boundedCocyclesZeroLinearEquiv ρ)

/-- Definitional unfolding of `boundedH0LinearEquiv`. -/
theorem boundedH0LinearEquiv_def (ρ : Representation k G V) [ρ.IsIsometric] :
    boundedH0LinearEquiv ρ = (Submodule.quotEquivOfEqBot (boundedCoboundariesInCocycles ρ 0)
      (boundedCoboundariesInCocycles_zero_eq_bot ρ)).trans (boundedCocyclesZeroLinearEquiv ρ) := rfl

/-- Evaluation of `boundedH0LinearEquiv ρ` on a bounded `0`-cocycle class `π_b^0(z)`. -/
@[simp, grind =]
theorem boundedH0LinearEquiv_boundedCohomologyπ (ρ : Representation k G V) [ρ.IsIsometric]
    (z : boundedCocycles ρ 0) :
    boundedH0LinearEquiv ρ (boundedCohomologyπ ρ 0 z) = boundedCocyclesZeroLinearEquiv ρ z := rfl

/-- Coercing `boundedH0LinearEquiv ρ (boundedCohomologyπ ρ 0 z)` to `V` yields `z ![]`. -/
@[simp, grind =]
theorem coe_boundedH0LinearEquiv_boundedCohomologyπ (ρ : Representation k G V) [ρ.IsIsometric]
    (z : boundedCocycles ρ 0) :
    (boundedH0LinearEquiv ρ (boundedCohomologyπ ρ 0 z) : V) = (z : ℓ^∞(Fin 0 → G, V)) ![] := rfl

/-- Evaluation of the inverse of `boundedH0LinearEquiv ρ` on an invariant vector `v`. -/
@[simp, grind =] theorem boundedH0LinearEquiv_symm_apply (ρ : Representation k G V) [ρ.IsIsometric]
    (v : ρ.invariants) :
    (boundedH0LinearEquiv ρ).symm v =
      boundedCohomologyπ ρ 0 ((boundedCocyclesZeroLinearEquiv ρ).symm v) := rfl

/-- Under `boundedH0LinearEquiv`, the Gromov seminorm on `H_b^0(G; V)` equals the ambient norm on
`V^G ⊆ V`. -/
@[simp]
theorem gromovSeminorm_eq_norm_boundedH0LinearEquiv (ρ : Representation k G V) [ρ.IsIsometric]
    (α : BoundedCohomology ρ 0) : gromovSeminorm α = ‖(boundedH0LinearEquiv ρ α : V)‖ := by
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective ρ 0 α
  rw [coe_boundedH0LinearEquiv_boundedCohomologyπ]
  refine le_antisymm ((gromovSeminorm_le_norm z).trans_eq (norm_boundedCochain_zero_eq _)) ?_
  rw [le_gromovSeminorm_iff]; intro w hw
  rw [boundedCohomologyπ_eq_iff, boundedCoboundaries_zero, Submodule.mem_bot, sub_eq_zero] at hw
  rw [norm_boundedCochain_zero_eq, hw]

end DegreeZero

section DegreeOneTrivial

/-- In degree `1` with trivial `ℝ`-action on a real normed space `V`, every bounded `1`-cocycle on a
monoid `G` vanishes: `Z_b^1(G; V) = ⊥`. -/
@[simp] theorem boundedCocycles_one_trivial_eq_bot (G V : Type*) [Monoid G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    boundedCocycles (Representation.trivial ℝ G V) 1 = ⊥ := by
  rw [eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]; ext g
  simp only [lp.coeFn_zero, Pi.zero_apply]
  have hmul : ∀ x y : G, c ![x * y] = c ![x] + c ![y] := fun x y ↦ by
    have hxy : c ![y] - c ![x * y] + c ![x] = 0 := by
      have h0 : boundedD (Representation.trivial ℝ G V) 1 c ![x, y] = 0 := by
        rw [mem_boundedCocycles_iff.mp hc]; rfl
      rwa [boundedD_one_apply] at h0
    calc
      c ![x * y] = c ![y] - (c ![y] - c ![x * y] + c ![x]) + c ![x] := by abel
      _ = c ![x] + c ![y] := by rw [hxy, sub_zero, add_comm]
  have hpow : ∀ (x : G) (m : ℕ), c ![x ^ m] = m • c ![x] := fun x m ↦ by
    induction m with
    | zero =>
      have h1 : c ![1] + 0 = c ![1] + c ![1] := by rw [add_zero, ← hmul 1 1, one_mul]
      simpa [pow_zero] using (add_left_cancel h1).symm
    | succ m ih => rw [pow_succ, hmul, ih, succ_nsmul]
  have hg_eq : g = ![g 0] := by ext i; fin_cases i; rfl
  rw [hg_eq]
  by_contra hne
  have hpos : 0 < ‖c ![g 0]‖ := norm_pos_iff.mpr hne
  obtain ⟨m, hm⟩ := exists_nat_gt (‖c‖ / ‖c ![g 0]‖)
  have hle : (m : ℝ) * ‖c ![g 0]‖ ≤ ‖c‖ := calc
    (m : ℝ) * ‖c ![g 0]‖ = ‖(m : ℝ) • c ![g 0]‖ := by rw [norm_smul, Real.norm_natCast]
    _ = ‖m • c ![g 0]‖ := by rw [Nat.cast_smul_eq_nsmul]
    _ = ‖c ![g 0 ^ m]‖ := by rw [← hpow (g 0) m]
    _ ≤ ‖c‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero c ![g 0 ^ m]
  exact not_lt_of_ge hle ((div_lt_iff₀ hpos).mp hm)

/-- In degree `1` with trivial `ℝ`-action on `V`, `H_b^1(G; V)` is a subsingleton. -/
instance instSubsingletonBoundedCohomologyOneTrivial (G V : Type*) [Monoid G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Subsingleton (BoundedCohomology (Representation.trivial ℝ G V) 1) := by
  refine ⟨fun α β ↦ ?_⟩
  obtain ⟨z, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ G V) 1 α
  obtain ⟨w, rfl⟩ := boundedCohomologyπ_surjective (Representation.trivial ℝ G V) 1 β
  have hz : (z : ℓ^∞(Fin 1 → G, V)) = 0 :=
    Submodule.mem_bot (R := ℝ).mp (boundedCocycles_one_trivial_eq_bot G V ▸ z.2)
  have hw : (w : ℓ^∞(Fin 1 → G, V)) = 0 :=
    Submodule.mem_bot (R := ℝ).mp (boundedCocycles_one_trivial_eq_bot G V ▸ w.2)
  exact congr_arg _ (Subtype.ext (hz.trans hw.symm))

/-- Every class in `H_b^1(G; V)` for a trivial real representation vanishes. -/
theorem boundedCohomology_one_trivial_eq_zero {G V : Type*} [Monoid G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : BoundedCohomology (Representation.trivial ℝ G V) 1) : α = 0 := Subsingleton.elim α 0

end DegreeOneTrivial

section Functoriality

variable {k H G V W U : Type*} [NontriviallyNormedField k] [Monoid H] [Monoid G]
  [NormedAddCommGroup V] [NormedSpace k V]
  [NormedAddCommGroup W] [NormedSpace k W]
  [NormedAddCommGroup U] [NormedSpace k U]

private lemma norm_boundedCochainMapFun_le (θ : H →* G) (Φ : V →L[k] W) (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) (h : Fin n → H) : ‖Φ (c (θ ∘ h))‖ ≤ ‖Φ‖ * ‖c‖ := (Φ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c (θ ∘ h))
      (ContinuousLinearMap.opNorm_nonneg Φ))

/-- Functorial cochain map `C_b^n(G; V) →ₗ[k] C_b^n(H; W)` induced by `θ : H →* G` and `Φ : V →L[k]
W`, sending `c` to `h ↦ Φ (c (θ ∘ h))`. -/
noncomputable def boundedCochainMap (θ : H →* G) (Φ : V →L[k] W) (n : ℕ) :
    ℓ^∞(Fin n → G, V) →ₗ[k] ℓ^∞(Fin n → H, W) where
  toFun c := BoundedCochain.ofBound (fun h ↦ Φ (c (θ ∘ h))) (‖Φ‖ * ‖c‖)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Φ) (norm_nonneg c))
    (by exact norm_boundedCochainMapFun_le θ Φ n c)
  map_add' _ _ := by ext; simp only [BoundedCochain.ofBound_apply, lp.coeFn_add, Pi.add_apply,
    map_add]
  map_smul' _ _ := by ext; simp only [BoundedCochain.ofBound_apply, lp.coeFn_smul, Pi.smul_apply,
    map_smul, RingHom.id_apply]

/-- Definitional unfolding of the underlying function of `boundedCochainMap θ Φ n c`. -/
theorem boundedCochainMap_def (θ : H →* G) (Φ : V →L[k] W) (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    (boundedCochainMap θ Φ n c : (Fin n → H) → W) = fun h ↦ Φ (c (θ ∘ h)) := rfl

/-- Pointwise evaluation of `boundedCochainMap θ Φ n c` at `h`. -/
@[simp, grind =] theorem boundedCochainMap_apply (θ : H →* G) (Φ : V →L[k] W) (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) (h : Fin n → H) : boundedCochainMap θ Φ n c h = Φ (c (θ ∘ h)) := rfl

/-- Functorial identity law for `boundedCochainMap`. -/
@[simp] theorem boundedCochainMap_id (n : ℕ) :
    boundedCochainMap (MonoidHom.id G) (ContinuousLinearMap.id k V) n = LinearMap.id := by ext; rfl

/-- Functorial composition law for `boundedCochainMap`. -/
theorem boundedCochainMap_comp {K : Type*} [Monoid K]
    (θ₂ : K →* H) (θ₁ : H →* G) (Ψ : W →L[k] U) (Φ : V →L[k] W) (n : ℕ) :
    boundedCochainMap (θ₁.comp θ₂) (Ψ.comp Φ) n =
      (boundedCochainMap θ₂ Ψ n).comp (boundedCochainMap θ₁ Φ n) := by ext; rfl

/-- Supremum-norm bound `‖f^*(c)‖_∞ ≤ ‖Φ‖ * ‖c‖_∞` for `boundedCochainMap θ Φ n`. -/
theorem norm_boundedCochainMap_le (θ : H →* G) (Φ : V →L[k] W) (n : ℕ)
    (c : ℓ^∞(Fin n → G, V)) : ‖boundedCochainMap θ Φ n c‖ ≤ ‖Φ‖ * ‖c‖ := by
  exact BoundedCochain.norm_ofBound_le _ _
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Φ) (norm_nonneg c))
    (norm_boundedCochainMapFun_le θ Φ n c)

/-- Equivariance of `Φ : V →L[k] W` along `θ : H →* G` implies commutation with `boundedD`. -/
theorem boundedD_boundedCochainMap {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v))
    (n : ℕ) (c : ℓ^∞(Fin n → G, V)) :
    boundedD ρ_W n (boundedCochainMap θ Φ n c) =
      boundedCochainMap θ Φ (n + 1) (boundedD ρ_V n c) := by
  apply lp.ext; funext h
  change boundedD ρ_W n (boundedCochainMap θ Φ n c) h =
    boundedCochainMap θ Φ (n + 1) (boundedD ρ_V n c) h
  rw [boundedD_apply, boundedCochainMap_apply, boundedCochainMap_apply, boundedD_apply, map_add,
    map_sum]
  refine congr_arg₂ (· + ·) (hΦ (h 0) _).symm (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [boundedCochainMap_apply, map_smul, Fin.comp_contractNth (· * ·) (· * ·) (map_mul θ) j h]

/-- `boundedCochainMap θ Φ n` preserves bounded `n`-cocycles. -/
theorem boundedCochainMap_mem_boundedCocycles {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v))
    {n : ℕ} {z : ℓ^∞(Fin n → G, V)} (hz : z ∈ boundedCocycles ρ_V n) :
    boundedCochainMap θ Φ n z ∈ boundedCocycles ρ_W n := by
  rw [mem_boundedCocycles_iff] at hz ⊢
  rw [boundedD_boundedCochainMap θ Φ hΦ n z, hz, map_zero]

/-- `boundedCochainMap θ Φ n` preserves bounded `n`-coboundaries. -/
theorem boundedCochainMap_mem_boundedCoboundaries {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v))
    {n : ℕ} {b : ℓ^∞(Fin n → G, V)} (hb : b ∈ boundedCoboundaries ρ_V n) :
    boundedCochainMap θ Φ n b ∈ boundedCoboundaries ρ_W n := by
  cases n with
  | zero => rw [boundedCoboundaries_zero, Submodule.mem_bot] at hb ⊢; rw [hb, map_zero]
  | succ n => rcases hb with ⟨c, rfl⟩; exact ⟨_, boundedD_boundedCochainMap θ Φ hΦ n c⟩

/-- Induced `k`-linear map on bounded `n`-cocycles `Z_b^n(G; V) →ₗ[k] Z_b^n(H; W)`. -/
noncomputable def boundedCocyclesMap {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v)) (n : ℕ) :
    boundedCocycles ρ_V n →ₗ[k] boundedCocycles ρ_W n :=
  ((boundedCochainMap θ Φ n).comp (boundedCocycles ρ_V n).subtype).codRestrict
    (boundedCocycles ρ_W n) fun z ↦ boundedCochainMap_mem_boundedCocycles θ Φ hΦ z.2

/-- The underlying bounded cochain of `boundedCocyclesMap θ Φ hΦ n z` is
`boundedCochainMap θ Φ n z`. -/
@[simp, grind =] theorem coe_boundedCocyclesMap_apply {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v))
    (n : ℕ) (z : boundedCocycles ρ_V n) :
    (boundedCocyclesMap θ Φ hΦ n z : ℓ^∞(Fin n → H, W)) =
      boundedCochainMap θ Φ n (z : ℓ^∞(Fin n → G, V)) := rfl

/-- Induced `k`-linear homomorphism `H_b^n(G; V) →ₗ[k] H_b^n(H; W)` on bounded group cohomology. -/
noncomputable def boundedCohomologyMap {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v)) (n : ℕ) :
    BoundedCohomology ρ_V n →ₗ[k] BoundedCohomology ρ_W n :=
  Submodule.mapQ (boundedCoboundariesInCocycles ρ_V n) (boundedCoboundariesInCocycles ρ_W n)
    (boundedCocyclesMap θ Φ hΦ n) fun _ hz ↦ boundedCochainMap_mem_boundedCoboundaries θ Φ hΦ hz

/-- Definitional unfolding of `boundedCohomologyMap`. -/
theorem boundedCohomologyMap_def {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v)) (n : ℕ) :
    boundedCohomologyMap θ Φ hΦ n =
      Submodule.mapQ (boundedCoboundariesInCocycles ρ_V n) (boundedCoboundariesInCocycles ρ_W n)
        (boundedCocyclesMap θ Φ hΦ n) (fun _ hz ↦
          boundedCochainMap_mem_boundedCoboundaries θ Φ hΦ hz) := rfl

/-- Evaluation of `boundedCohomologyMap θ Φ hΦ n` on a bounded cocycle class `π_b^n(z)`. -/
@[simp, grind =] theorem boundedCohomologyMap_boundedCohomologyπ {ρ_V : Representation k G V}
    [ρ_V.IsIsometric] {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v)) (n : ℕ) (z : boundedCocycles ρ_V n) :
    boundedCohomologyMap θ Φ hΦ n (boundedCohomologyπ ρ_V n z) =
      boundedCohomologyπ ρ_W n (boundedCocyclesMap θ Φ hΦ n z) := rfl

/-- Functorial identity law for `boundedCohomologyMap`. -/
@[simp] theorem boundedCohomologyMap_id (ρ_V : Representation k G V) [ρ_V.IsIsometric] (n : ℕ) :
    boundedCohomologyMap (ρ_V := ρ_V) (ρ_W := ρ_V) (MonoidHom.id G) (ContinuousLinearMap.id k V)
      (fun _ _ ↦ rfl) n = LinearMap.id := by
  ext ⟨z, hz⟩; exact congr_arg (boundedCohomologyπ ρ_V n) (Subtype.ext (by ext g; rfl))

/-- Functorial composition law for `boundedCohomologyMap` on bounded group cohomology. -/
theorem boundedCohomologyMap_comp {K : Type*} [Monoid K]
    {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric]
    {ρ_U : Representation k K U} [ρ_U.IsIsometric]
    (θ₂ : K →* H) (θ₁ : H →* G) (Ψ : W →L[k] U) (Φ : V →L[k] W)
    (hΨ : ∀ (x : K) (w : W), Ψ (ρ_W (θ₂ x) w) = ρ_U x (Ψ w))
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ₁ h) v) = ρ_W h (Φ v)) (n : ℕ) :
    boundedCohomologyMap (θ₁.comp θ₂) (Ψ.comp Φ)
      (fun x v ↦ by simp only [ContinuousLinearMap.comp_apply, MonoidHom.comp_apply, hΦ, hΨ]) n =
      (boundedCohomologyMap θ₂ Ψ hΨ n).comp (boundedCohomologyMap θ₁ Φ hΦ n) := by
  ext ⟨z, hz⟩; exact congr_arg (boundedCohomologyπ ρ_U n) (Subtype.ext (by ext x; rfl))

/-- Quantitative Gromov seminorm bound `‖H_b^n(θ, Φ)(α)‖_∞ ≤ ‖Φ‖ * ‖α‖_∞`. -/
theorem gromovSeminorm_boundedCohomologyMap_le {ρ_V : Representation k G V} [ρ_V.IsIsometric]
    {ρ_W : Representation k H W} [ρ_W.IsIsometric] (θ : H →* G) (Φ : V →L[k] W)
    (hΦ : ∀ (h : H) (v : V), Φ (ρ_V (θ h) v) = ρ_W h (Φ v))
    (n : ℕ) (α : BoundedCohomology ρ_V n) :
    gromovSeminorm (boundedCohomologyMap θ Φ hΦ n α) ≤ ‖Φ‖ * gromovSeminorm α :=
  gromovSeminorm_le_mul_of_forall_cocycle (ContinuousLinearMap.opNorm_nonneg Φ) α fun z hz ↦ by
    rw [← hz, boundedCohomologyMap_boundedCohomologyπ]
    exact (gromovSeminorm_le_norm _).trans (norm_boundedCochainMap_le θ Φ n _)

/-- Pullback along `θ : H →* G` with `Φ = ContinuousLinearMap.id k V` is Gromov-seminorm
nonincreasing (`≤ ‖α‖_∞`). -/
theorem gromovSeminorm_boundedCohomologyPullback_le {ρ_V : Representation k G V}
    [ρ_V.IsIsometric] (θ : H →* G) (n : ℕ) (α : BoundedCohomology ρ_V n) :
    gromovSeminorm
      (boundedCohomologyMap (ρ_V := ρ_V) (ρ_W := ρ_V.comp θ) θ (ContinuousLinearMap.id k V)
        (fun _ _ ↦ rfl) n α) ≤ gromovSeminorm α :=
  (gromovSeminorm_boundedCohomologyMap_le θ (ContinuousLinearMap.id k V) (fun _ _ ↦ rfl) n α).trans
    <| by simpa using mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le (𝕜 := k) (E := V))
            (gromovSeminorm_nonneg α)

end Functoriality

end groupCohomology
