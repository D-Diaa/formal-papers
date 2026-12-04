module

public import PaperLib.RepresentationTheory.Weingarten.WeingartenHeckeInverse

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Orthogonal Weingarten Monotone-Walk $1/N$ Series

Convergent monotone-walk $1/N$ series expansion for the orthogonal Weingarten function and
double-coset invariance of walk counts, continuing
`PaperLib.RepresentationTheory.Weingarten.WeingartenHeckeInverse`:

- **Even monotone walks and lower bound**: `Weingarten.sub_cosetComponentCount_prod_swap_mul_le`,
  `Weingarten.IsEvenMonotoneWalk`, `Weingarten.orthoMonotoneWalkCount`.
- **Convergent $1/N$ expansion and double-coset invariance**:
  `Weingarten.hasSum_orthoWeingartenComplex_natCast`,
  `Weingarten.hasSum_re_orthoWeingartenComplex_natCast`, and
  `Weingarten.orthoMonotoneWalkCount_eq_of_pairCosetType_eq`.

## Main declarations

- `Weingarten.sub_cosetComponentCount_prod_swap_mul_le`, `Weingarten.IsEvenMonotoneWalk`,
  `Weingarten.isEvenMonotoneWalk_iff`, `Weingarten.orthoMonotoneWalkCount`,
  `Weingarten.orthoMonotoneWalkCount_def`.
- `Weingarten.orthoMonotoneWalkCount_eq_of_pairCosetType_eq`,
  `Weingarten.hasSum_orthoWeingartenComplex_natCast`,
  `Weingarten.hasSum_re_orthoWeingartenComplex_natCast`.
-/

public section

namespace Weingarten

open TauCeti
open scoped Matrix BigOperators MonoidAlgebra

private lemma two_pow_mul_factorial_ne_zero (d : ℕ) : ((2 ^ d * d.factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) d.factorial_pos).ne'

private lemma coeff_single_one_mul {G : Type*} [Group G] (g q : G) (Y : MonoidAlgebra ℂ G) :
    (MonoidAlgebra.single g 1 * Y).coeff (g * q) = Y.coeff q := by
  classical
  induction Y using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]
  | add a b iha ihb => simp [mul_add, iha, ihb]
  | smul c a iha => simp [Algebra.mul_smul_comm, iha]

private noncomputable def leftRegCLM {G : Type*} [Group G] [Fintype G] (g : G) :
    (G → ℂ) →L[ℂ] (G → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v π ↦ v (g⁻¹ * π)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun v ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun π ↦ norm_le_pi_norm v (g⁻¹ * π))

private lemma norm_leftRegCLM_le {G : Type*} [Group G] [Fintype G] (g : G) :
    ‖leftRegCLM g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def leftRegMonoidHom (G : Type*) [Group G] [Fintype G] :
    G →* ((G → ℂ) →L[ℂ] (G → ℂ)) where
  toFun := leftRegCLM
  map_one' := by ext v π; simp [leftRegCLM]
  map_mul' g₁ g₂ := by ext v π; simp [leftRegCLM, mul_assoc]

private noncomputable def leftRegAlgHom (G : Type*) [Group G] [Fintype G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] ((G → ℂ) →L[ℂ] (G → ℂ)) :=
  MonoidAlgebra.lift ℂ _ _ (leftRegMonoidHom G)

private lemma leftRegAlgHom_single {G : Type*} [Group G] [Fintype G] (g : G) (c : ℂ) :
    leftRegAlgHom G (MonoidAlgebra.single g c) = c • leftRegCLM g :=
  MonoidAlgebra.lift_single (leftRegMonoidHom G) g c

private noncomputable def evalCoeffCLM {G : Type*} [Group G] [Fintype G] (π : G) :
    ((G → ℂ) →L[ℂ] (G → ℂ)) →L[ℂ] ℂ := by
  classical
  exact (ContinuousLinearMap.proj π).comp
    (ContinuousLinearMap.apply ℂ (G → ℂ) (Pi.single (1 : G) (1 : ℂ) : G → ℂ))

private lemma evalCoeffCLM_leftRegAlgHom {G : Type*} [Group G] [Fintype G]
    (x : MonoidAlgebra ℂ G) (π : G) :
    evalCoeffCLM π (leftRegAlgHom G x) = x.coeff π := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, leftRegAlgHom_single, one_smul]
    change (Pi.single (1 : G) (1 : ℂ) : G → ℂ) (g⁻¹ * π) =
      (MonoidAlgebra.single g (1 : ℂ)).coeff π
    by_cases h : g = π
    · subst h; simp
    · have h1 : g⁻¹ * π ≠ 1 := fun heq ↦ h (inv_mul_eq_one.mp heq)
      simp [Pi.single_eq_of_ne h1, MonoidAlgebra.coeff_single, h]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | smul c a iha => simp [map_smul, iha]

private lemma isUnit_of_isUnit_leftRegAlgHom {G : Type*} [Group G] [Fintype G]
    {x : MonoidAlgebra ℂ G} (hu : IsUnit (leftRegAlgHom G x)) : IsUnit x := by
  let L : MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G := LinearMap.mulLeft ℂ x
  have hinj : Function.Injective L := fun a b hab ↦ by
    have hmap : leftRegAlgHom G x * leftRegAlgHom G a = leftRegAlgHom G x * leftRegAlgHom G b := by
      rw [← map_mul, ← map_mul]; exact congrArg (leftRegAlgHom G) hab
    have heq := hu.mul_left_cancel hmap
    exact MonoidAlgebra.ext (Finsupp.ext fun π ↦ by
      rw [← evalCoeffCLM_leftRegAlgHom, ← evalCoeffCLM_leftRegAlgHom, heq])
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  change x * y = 1 at hy
  exact ⟨⟨x, y, hy, hinj (by change x * (y * x) = x * 1; rw [← mul_assoc, hy, one_mul, mul_one])⟩,
    rfl⟩

private lemma norm_leftRegAlgHom_jucysMurphy_two_mul_le {d : ℕ} (r : Fin d) :
    ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖ ≤
      ((2 * d - 2 : ℕ) : ℝ) := by
  rw [Equiv.Perm.jucysMurphy_def, map_sum]
  have hterm (x : Fin (2 * d)) :
      ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
          (MonoidAlgebra.single (Equiv.swap x ⟨2 * r.1, by omega⟩) 1)‖ ≤ 1 := by
    rw [leftRegAlgHom_single, one_smul]
    exact norm_leftRegCLM_le (Equiv.swap x ⟨2 * r.1, by omega⟩)
  have hcard : (Finset.univ.filter fun x : Fin (2 * d) ↦ x < ⟨2 * r.1, by omega⟩).card =
      2 * r.1 := by
    rw [show (Finset.univ.filter fun x : Fin (2 * d) ↦ x < ⟨2 * r.1, by omega⟩) =
      Finset.Iio ⟨2 * r.1, by omega⟩ by ext x; simp, Fin.card_Iio]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  exact_mod_cast (by have := r.2; omega : 2 * r.1 ≤ 2 * d - 2)

private lemma list_prod_isUnit {M : Type*} [Monoid M] :
    ∀ {L : List M}, (∀ a ∈ L, IsUnit a) → IsUnit L.prod
  | [], _ => isUnit_one
  | a :: _, h => (h a List.mem_cons_self).mul
      (list_prod_isUnit fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

private lemma norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one {d : ℕ} {w : ℂ}
    (hw : ((2 * d - 2 : ℕ) : ℝ) < ‖w‖) (r : Fin d) :
    ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
        ((-w⁻¹) • Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖ < 1 := by
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (Nat.cast_nonneg _) hw
  rw [map_smul, norm_smul, norm_neg, norm_inv]
  calc
    ‖w‖⁻¹ * ‖leftRegAlgHom _ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖
      ≤ ‖w‖⁻¹ * ((2 * d - 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_leftRegAlgHom_jucysMurphy_two_mul_le r)
          (inv_nonneg.mpr hw_pos.le)
    _ < ‖w‖⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left hw (inv_pos.mpr hw_pos)
    _ = 1 := inv_mul_cancel₀ hw_pos.ne'


/-! ### 2. Convergent $1/N$ monotone-walk expansion and concrete evaluations -/

/-- Multiplying an element `ζ ∈ hyperoctahedralPairSubgroup d` on the left by `L.length`
transpositions reduces `cosetComponentCount` below `d` by at most `L.length`. -/
theorem sub_cosetComponentCount_prod_swap_mul_le {d : ℕ}
    {L : List (Equiv.Perm (Fin (2 * d)))} (hL : ∀ τ ∈ L, τ.IsSwap)
    {ζ : Equiv.Perm (Fin (2 * d))} (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    d - cosetComponentCount (L.prod * ζ) ≤ L.length := by
  rw [show L.prod * ζ = 1 * L.prod * ζ by simp,
    cosetComponentCount_mul_mem_hyperoctahedralPairSubgroup (one_mem _) hζ]
  induction L with
  | nil => simp [cosetComponentCount_one]
  | cons τ L ih =>
    obtain ⟨a, b, hab, rfl⟩ := hL τ List.mem_cons_self
    have ih' := ih fun ρ hρ ↦ hL ρ (List.mem_cons_of_mem _ hρ)
    set σ := L.prod
    set u := σ * basePairing d * σ⁻¹
    have hu_ne : u a ≠ u b := fun h ↦ hab (u.injective h)
    have hstep1 := (cosetLoopPerm σ).orbitCount_swap_mul_ite hu_ne
    have hstep2 := (Equiv.swap (u a) (u b) * cosetLoopPerm σ).orbitCount_swap_mul_ite hab
    have hloop := cosetLoopPerm_swap_mul a b σ
    have hc1 := orbitCount_cosetLoopPerm σ
    have hc2 := orbitCount_cosetLoopPerm (Equiv.swap a b * σ)
    have hle1 := cosetComponentCount_le σ
    have hle2 := cosetComponentCount_le (Equiv.swap a b * σ)
    rw [List.prod_cons, List.length_cons]
    rw [hloop] at hc2
    change TauCeti.orbitCount (Equiv.swap a b * (Equiv.swap (u a) (u b) * cosetLoopPerm σ)) =
      2 * cosetComponentCount (Equiv.swap a b * σ) at hc2
    dsimp only [σ] at ih' hc1 hc2 hstep1 hstep2
    split_ifs at hstep1 hstep2 <;> omega

/-- A list `L : List (Fin (2 * d) × Fin (2 * d))` is an **even monotone walk** if every
`(i, j) ∈ L` satisfies `i < j` with `j` even, and the second coordinates `L.map Prod.snd` are
weakly increasing. -/
def IsEvenMonotoneWalk {d : ℕ} (L : List (Fin (2 * d) × Fin (2 * d))) : Prop :=
  (∀ p ∈ L, p.1 < p.2 ∧ Even p.2.1) ∧ (L.map Prod.snd).Pairwise (· ≤ ·)

/-- Unfolding characterization of `Weingarten.IsEvenMonotoneWalk`. -/
@[simp, grind =]
theorem isEvenMonotoneWalk_iff {d : ℕ} (L : List (Fin (2 * d) × Fin (2 * d))) :
    IsEvenMonotoneWalk L ↔
      (∀ p ∈ L, p.1 < p.2 ∧ Even p.2.1) ∧ (L.map Prod.snd).Pairwise (· ≤ ·) := Iff.rfl

/-- Number of even monotone walks of length `d - cosetComponentCount σ + k` whose transposition
product lies in the left coset `σ * hyperoctahedralPairSubgroup d`. -/
noncomputable def orthoMonotoneWalkCount {d : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin (2 * d))) : ℕ :=
  Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
    IsEvenMonotoneWalk L ∧
      L.length = d - cosetComponentCount σ + k ∧
      σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d }

/-- Definitional formula for `Weingarten.orthoMonotoneWalkCount`. -/
theorem orthoMonotoneWalkCount_def {d : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin (2 * d))) :
    orthoMonotoneWalkCount k σ =
      Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧
          L.length = d - cosetComponentCount σ + k ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } := by rfl

private lemma walkSubtype_injective (d m : ℕ) (P : List (Fin (2 * d) × Fin (2 * d)) → Prop) :
    Function.Injective
      (fun (L : { L : List (Fin (2 * d) × Fin (2 * d)) // P L ∧ L.length = m }) (i : Fin m) ↦
        L.1[i.1]'(by rw [L.2.2]; exact i.2)) := by
  intro L₁ L₂ h
  refine Subtype.ext (List.ext_getElem (L₁.2.2.trans L₂.2.2.symm) fun i hi₁ _ ↦ ?_)
  exact congrFun h ⟨i, by rw [← L₁.2.2]; exact hi₁⟩

private instance instFiniteWalkSubtype (d m : ℕ) (P : List (Fin (2 * d) × Fin (2 * d)) → Prop) :
    Finite { L : List (Fin (2 * d) × Fin (2 * d)) // P L ∧ L.length = m } :=
  Finite.of_injective _ (walkSubtype_injective d m P)

private lemma card_walkSubtype_le (d m : ℕ) (P : List (Fin (2 * d) × Fin (2 * d)) → Prop) :
    Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) // P L ∧ L.length = m } ≤
      (4 * d ^ 2) ^ m := by
  have hinj := walkSubtype_injective d m P
  calc
    Nat.card { L // P L ∧ L.length = m }
      ≤ Nat.card (Fin m → Fin (2 * d) × Fin (2 * d)) := Nat.card_le_card_of_injective _ hinj
    _ = (4 * d ^ 2) ^ m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]; ring

private abbrev BoundedEvenWalk (d r m : ℕ) : Type :=
  { L : List (Fin (2 * d) × Fin (2 * d)) //
    (IsEvenMonotoneWalk L ∧ ∀ p ∈ L, p.2.1 < 2 * r) ∧ L.length = m }

private instance instFiniteBoundedEvenWalk (d r m : ℕ) : Finite (BoundedEvenWalk d r m) :=
  Finite.of_injective _ (walkSubtype_injective d m _)

private noncomputable def evenJMHomog (d : ℕ) :
    (r : ℕ) → r ≤ d → ℕ → MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))
  | 0, _, m => if m = 0 then 1 else 0
  | r + 1, hr, m =>
    ∑ kl ∈ Finset.antidiagonal m,
      evenJMHomog d r (Nat.le_of_succ_le hr) kl.1 *
        (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩) ^ kl.2

private lemma jucysMurphy_two_mul_pow_eq_sum {d r : ℕ} (hr : r + 1 ≤ d) (n : ℕ) :
    (Equiv.Perm.jucysMurphy ℂ (⟨2 * r, by omega⟩ : Fin (2 * d))) ^ n =
      ∑ f : Fin n → Fin (2 * r),
        MonoidAlgebra.single
          ((List.ofFn fun s ↦ Equiv.swap (⟨(f s).1, by omega⟩ : Fin (2 * d))
            ⟨2 * r, by omega⟩).prod) 1 := by
  induction n with
  | zero => simp [MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ', ih, Equiv.Perm.jucysMurphy_def]
    let emb : Fin (2 * r) ↪ Fin (2 * d) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hfilt : (Finset.univ.filter fun x : Fin (2 * d) ↦ x < ⟨2 * r, by omega⟩) =
        (Finset.univ : Finset (Fin (2 * r))).map emb := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
    rw [hfilt, Finset.sum_map, Finset.sum_mul]
    have hcons :
        (∑ p : Fin (2 * r) × (Fin n → Fin (2 * r)),
          MonoidAlgebra.single ((List.ofFn fun s : Fin (n + 1) ↦ Equiv.swap
            (⟨(Fin.cons (α := fun _ ↦ Fin (2 * r)) p.1 p.2 s).1, by omega⟩ : Fin (2 * d))
            ⟨2 * r, by omega⟩).prod) (1 : ℂ)) =
        ∑ f : Fin (n + 1) → Fin (2 * r),
          MonoidAlgebra.single ((List.ofFn fun s ↦ Equiv.swap (⟨(f s).1, by omega⟩ : Fin (2 * d))
            ⟨2 * r, by omega⟩).prod) (1 : ℂ) :=
      Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin (2 * r)) _ _ fun _ ↦ rfl
    rw [← hcons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, mul_one]; congr 1
    rw [List.ofFn_succ, List.prod_cons]; rfl

private lemma list_eq_filter_append_filter {α : Type*} {R : α → α → Prop} (P : α → Bool)
    (hmono : ∀ x y, R x y → P x = false → P y = false) :
    ∀ {L : List α}, L.Pairwise R → L = L.filter P ++ L.filter (fun x ↦ !P x)
  | [], _ => rfl
  | a :: L, hL => by
    rw [List.pairwise_cons] at hL
    cases hPa : P a
    · have hall : ∀ b ∈ a :: L, P b = false := fun b hb ↦ (List.mem_cons.mp hb).elim
        (fun h ↦ h ▸ hPa) (fun hbL ↦ hmono a b (hL.1 b hbL) hPa)
      rw [List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hall b hb], List.nil_append,
        List.filter_eq_self.mpr fun b hb ↦ by simp [hall b hb]]
    · simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact congrArg (a :: ·) (list_eq_filter_append_filter P hmono hL.2)

private lemma mkTail_mem_evenWalk {d r k₂ : ℕ} (f : Fin k₂ → Fin (2 * r)) (hr : 2 * r < 2 * d) :
    ∀ p ∈ List.ofFn fun s : Fin k₂ ↦
        ((⟨(f s).1, lt_trans (f s).2 hr⟩ : Fin (2 * d)), (⟨2 * r, hr⟩ : Fin (2 * d))),
      p.1 < p.2 ∧ Even p.2.1 := fun p hp ↦ by
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨by simp [Fin.lt_def], ⟨r, by ring⟩⟩

private lemma boundedEvenWalk_split {d r m : ℕ} (L : BoundedEvenWalk d (r + 1) m) :
    let P : Fin (2 * d) × Fin (2 * d) → Bool := fun p ↦ decide (p.2.1 < 2 * r)
    L.1 = L.1.filter P ++ L.1.filter (fun p ↦ !P p) :=
  list_eq_filter_append_filter _ (fun _ _ hpq hp ↦ by
    simp only [decide_eq_false_iff_not] at hp ⊢; have := Fin.le_def.mp hpq; omega)
    (List.pairwise_map.mp L.2.1.1.2)

private lemma boundedEvenWalk_tail_prop {d r m : ℕ} (L : BoundedEvenWalk d (r + 1) m) :
    ∀ p ∈ L.1.filter (fun p ↦ !decide (p.2.1 < 2 * r)), p.2.1 = 2 * r ∧ p.1.1 < 2 * r :=
  fun p hp ↦ by
  have hm := List.mem_of_mem_filter hp
  have hnp : ¬ p.2.1 < 2 * r := by simpa using List.of_mem_filter hp
  obtain ⟨_, _⟩ := (L.2.1.1.1 p hm).2; have := L.2.1.2 p hm
  have := Fin.lt_def.mp (L.2.1.1.1 p hm).1; omega

private lemma boundedEvenWalk_append_tail_prop {d r k₁ k₂ : ℕ} (hr : r + 1 ≤ d)
    (L₁ : BoundedEvenWalk d r k₁) (f : Fin k₂ → Fin (2 * r)) :
    let tail : List (Fin (2 * d) × Fin (2 * d)) :=
      List.ofFn fun s ↦ (⟨(f s).1, by omega⟩, ⟨2 * r, by omega⟩)
    (IsEvenMonotoneWalk (L₁.1 ++ tail) ∧ ∀ p ∈ L₁.1 ++ tail, p.2.1 < 2 * (r + 1)) ∧
      (L₁.1 ++ tail).length = k₁ + k₂ := by
  intro tail
  refine ⟨⟨⟨fun p hp ↦ ?_, ?_⟩, fun p hp ↦ ?_⟩, by simp [tail, L₁.2.2]⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact L₁.2.1.1.1 p hp1
    · exact mkTail_mem_evenWalk f (by omega) p hp2
  · rw [List.map_append, List.pairwise_append]
    refine ⟨L₁.2.1.1.2, ?_, fun a ha b hb ↦ ?_⟩
    · simp only [tail, List.map_ofFn, Function.comp_def]
      rw [show (List.ofFn fun _ : Fin k₂ ↦ (⟨2 * r, by omega⟩ : Fin (2 * d))) =
          List.replicate k₂ (⟨2 * r, by omega⟩ : Fin (2 * d)) from
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
      exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      simp only [tail, List.map_ofFn, List.mem_ofFn] at hb; obtain ⟨s, rfl⟩ := hb
      exact Fin.le_def.mpr (Nat.le_of_lt (L₁.2.1.2 p hp))
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact lt_trans (L₁.2.1.2 p hp1) (by omega)
    · simp only [tail, List.mem_ofFn] at hp2; obtain ⟨s, rfl⟩ := hp2; dsimp; omega

private noncomputable def boundedEvenWalkStepEquiv {d r m : ℕ} (hr : r + 1 ≤ d) :
    (Σ k : Fin (m + 1), BoundedEvenWalk d r k.1 × (Fin (m - k.1) → Fin (2 * r))) ≃
      BoundedEvenWalk d (r + 1) m := by
  let P : Fin (2 * d) × Fin (2 * d) → Bool := fun p ↦ decide (p.2.1 < 2 * r)
  let mkTail (k₂ : ℕ) (f : Fin k₂ → Fin (2 * r)) : List (Fin (2 * d) × Fin (2 * d)) :=
    List.ofFn fun s ↦ (⟨(f s).1, by omega⟩, ⟨2 * r, by omega⟩)
  let toF : (Σ k : Fin (m + 1), BoundedEvenWalk d r k.1 × (Fin (m - k.1) → Fin (2 * r))) →
      BoundedEvenWalk d (r + 1) m := fun ⟨k₁, L₁, f⟩ ↦
    ⟨L₁.1 ++ mkTail (m - k₁.1) f,
      (boundedEvenWalk_append_tail_prop hr L₁ f).1,
      by rw [(boundedEvenWalk_append_tail_prop hr L₁ f).2]; omega⟩
  have hL1_len (L : BoundedEvenWalk d (r + 1) m) : (L.1.filter P).length ≤ m := by
    have h1 := List.length_filter_le P L.1; rw [L.2.2] at h1; exact h1
  have hL2_len (L : BoundedEvenWalk d (r + 1) m) :
      (L.1.filter fun p ↦ !P p).length = m - (L.1.filter P).length := by
    have hl : L.1.length = (L.1.filter P ++ L.1.filter fun p ↦ !P p).length :=
      congrArg List.length (boundedEvenWalk_split L)
    rw [List.length_append, L.2.2] at hl; omega
  let invF : BoundedEvenWalk d (r + 1) m →
      (Σ k : Fin (m + 1), BoundedEvenWalk d r k.1 × (Fin (m - k.1) → Fin (2 * r))) := fun L ↦
    ⟨⟨(L.1.filter P).length, Nat.lt_succ_of_le (hL1_len L)⟩,
      ⟨L.1.filter P, ⟨⟨⟨fun p hp ↦ L.2.1.1.1 p (List.mem_of_mem_filter hp), by
        have hpw := L.2.1.1.2
        rw [boundedEvenWalk_split L, List.map_append, List.pairwise_append] at hpw
        exact hpw.1⟩, fun p hp ↦ by simpa [P] using List.of_mem_filter hp⟩, rfl⟩⟩,
      fun s ↦
        have hs : s.1 < (L.1.filter fun p ↦ !P p).length := by rw [hL2_len L]; exact s.2
        ⟨((L.1.filter fun p ↦ !P p)[s.1]'hs).1.1,
          (boundedEvenWalk_tail_prop L _ (List.getElem_mem hs)).2⟩⟩
  refine ⟨toF, invF, fun ⟨⟨k₁, hk₁⟩, L₁, f⟩ ↦ ?_, fun L ↦ Subtype.ext ?_⟩
  · have hf1 : (L₁.1 ++ mkTail (m - k₁) f).filter P = L₁.1 := by
      rw [List.filter_append,
        List.filter_eq_self.mpr fun p hp ↦ by simp [P, L₁.2.1.2 p hp],
        List.filter_eq_nil_iff.mpr fun p hp ↦ by
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; simp [P],
        List.append_nil]
    have hf2 : (L₁.1 ++ mkTail (m - k₁) f).filter (fun p ↦ !P p) = mkTail (m - k₁) f := by
      rw [List.filter_append,
        List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [P, L₁.2.1.2 p hp], List.nil_append,
        List.filter_eq_self.mpr fun p hp ↦ by
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; simp [P]]
    have hlen1 : ((L₁.1 ++ mkTail (m - k₁) f).filter P).length = k₁ := by rw [hf1, L₁.2.2]
    refine Sigma.ext (Fin.ext hlen1) ?_
    change HEq (invF (toF ⟨⟨k₁, hk₁⟩, L₁, f⟩)).2 (L₁, f)
    dsimp only [invF, toF]
    have hf_sub : ∀ {a b : ℕ} (ha : a = b) (x : BoundedEvenWalk d r a)
        (g : Fin (m - a) → Fin (2 * r)) (x' : BoundedEvenWalk d r b)
        (g' : Fin (m - b) → Fin (2 * r)),
        x.1 = x'.1 → (∀ (s : Fin (m - a)), g s = g' ⟨s.1, ha ▸ s.2⟩) → HEq (x, g) (x', g') := by
      rintro _ _ rfl x g x' g' hx hg
      rw [heq_iff_eq]
      exact Prod.ext (Subtype.ext hx) (funext fun s ↦ hg s)
    refine hf_sub hlen1 _ _ _ _ hf1 fun s ↦ Fin.ext ?_
    have hs_lt : s.1 < m - k₁ := by have := s.2; omega
    have hs_filt : s.1 < ((L₁.1 ++ mkTail (m - k₁) f).filter (fun p ↦ !P p)).length := by
      rw [hf2]; simp [mkTail, hs_lt]
    have hget : ((L₁.1 ++ mkTail (m - k₁) f).filter (fun p ↦ !P p))[s.1]'hs_filt =
        (mkTail (m - k₁) f)[s.1]'(by simp [mkTail, hs_lt]) :=
      List.getElem_of_eq hf2 _
    have hget_val := congrArg (fun p : Fin (2 * d) × Fin (2 * d) ↦ p.1.1) hget
    simpa [mkTail] using hget_val
  · set L₁ := L.1.filter P; set L₂ := L.1.filter (fun p ↦ !P p)
    suffices htail : mkTail (m - L₁.length) (fun s ↦
        have hs : s.1 < L₂.length := by rw [hL2_len L]; exact s.2
        ⟨(L₂[s.1]'hs).1.1, (boundedEvenWalk_tail_prop L _ (List.getElem_mem hs)).2⟩) = L₂ by
      change L₁ ++ _ = L.1; rw [htail, ← boundedEvenWalk_split L]
    refine List.ext_getElem (by rw [List.length_ofFn]; exact (hL2_len L).symm) fun i hi₁ hi₂ ↦ ?_
    simp only [mkTail, List.getElem_ofFn]
    exact Prod.ext (Fin.ext rfl)
      (Fin.ext (boundedEvenWalk_tail_prop L _ (List.getElem_mem hi₂)).1.symm)

private lemma evenJMHomog_eq_sum_boundedEvenWalk (d : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d) (m : ℕ),
      evenJMHomog d r hr m =
        ∑ L ∈ (Fintype.ofFinite (BoundedEvenWalk d r m)).elems,
          MonoidAlgebra.single ((L.1.map fun p ↦ Equiv.swap p.1 p.2).prod) 1
  | 0, _, m => by
    dsimp only [evenJMHomog]
    by_cases hm : m = 0
    · subst hm
      have huniq : Unique (BoundedEvenWalk d 0 0) :=
        { default := ⟨[], ⟨⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩, rfl⟩⟩
          uniq := fun ⟨L, _, hlen⟩ ↦ Subtype.ext (List.length_eq_zero_iff.mp hlen) }
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hel : (Fintype.ofFinite (BoundedEvenWalk d 0 0)).elems = {huniq.default} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Fintype.ofFinite _).complete _, fun L _ ↦ huniq.uniq L⟩
      have hnil : huniq.default.1 = [] := List.length_eq_zero_iff.mp huniq.default.2.2
      rw [hel, Finset.sum_singleton, MonoidAlgebra.one_def, hnil]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; symm
      refine Finset.sum_eq_zero fun L _ ↦ ?_
      cases hL : L.1 with
      | nil => exact absurd (by simpa [hL] using L.2.2.symm) hm
      | cons p _ => exact absurd (L.2.1.2 p (hL ▸ List.mem_cons_self)) (Nat.not_lt_zero _)
  | r + 1, hr, m => by
    classical
    dsimp only [evenJMHomog]
    simp_rw [evenJMHomog_eq_sum_boundedEvenWalk d r (Nat.le_of_succ_le hr),
      jucysMurphy_two_mul_pow_eq_sum hr, Finset.sum_mul, Finset.mul_sum,
      MonoidAlgebra.single_mul_single, mul_one]
    have hstep (k₁ k₂ : ℕ) :
        (∑ L₁ ∈ (Fintype.ofFinite (BoundedEvenWalk d r k₁)).elems,
          ∑ f : Fin k₂ → Fin (2 * r),
            MonoidAlgebra.single ((L₁.1.map fun p ↦ Equiv.swap p.1 p.2).prod *
              (List.ofFn fun s ↦ Equiv.swap (⟨(f s).1, by omega⟩ : Fin (2 * d))
                ⟨2 * r, by omega⟩).prod) (1 : ℂ)) =
          ∑ p ∈ (Fintype.ofFinite (BoundedEvenWalk d r k₁)).elems ×ˢ
              (Finset.univ : Finset (Fin k₂ → Fin (2 * r))),
            MonoidAlgebra.single ((p.1.1.map fun q ↦ Equiv.swap q.1 q.2).prod *
              (List.ofFn fun s ↦ Equiv.swap (⟨(p.2 s).1, by omega⟩ : Fin (2 * d))
                ⟨2 * r, by omega⟩).prod) (1 : ℂ) :=
      (Finset.sum_product (s := (Fintype.ofFinite (BoundedEvenWalk d r k₁)).elems)
        (t := (Finset.univ : Finset (Fin k₂ → Fin (2 * r))))
        (f := fun p ↦ MonoidAlgebra.single ((p.1.1.map fun q ↦ Equiv.swap q.1 q.2).prod *
          (List.ofFn fun s ↦ Equiv.swap (⟨(p.2 s).1, by omega⟩ : Fin (2 * d))
            ⟨2 * r, by omega⟩).prod) (1 : ℂ))).symm
    have hanti : (∑ kl ∈ Finset.antidiagonal m,
        ∑ L₁ ∈ (Fintype.ofFinite (BoundedEvenWalk d r kl.1)).elems,
        ∑ f : Fin kl.2 → Fin (2 * r),
          MonoidAlgebra.single ((L₁.1.map fun p ↦ Equiv.swap p.1 p.2).prod *
            (List.ofFn fun s ↦ Equiv.swap (⟨(f s).1, by omega⟩ : Fin (2 * d))
              ⟨2 * r, by omega⟩).prod) (1 : ℂ)) =
        ∑ k : Fin (m + 1),
          ∑ p ∈ (Fintype.ofFinite (BoundedEvenWalk d r k.1)).elems ×ˢ
              (Finset.univ : Finset (Fin (m - k.1) → Fin (2 * r))),
            MonoidAlgebra.single ((p.1.1.map fun q ↦ Equiv.swap q.1 q.2).prod *
              (List.ofFn fun s ↦ Equiv.swap (⟨(p.2 s).1, by omega⟩ : Fin (2 * d))
                ⟨2 * r, by omega⟩).prod) (1 : ℂ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_coe_sort (Finset.range (m + 1))]
      refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_range.mp k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.1, Finset.mem_range.mpr k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun k _ ↦ hstep k.1 (m - k.1)
    rw [hanti, Finset.sum_sigma']
    symm
    refine Finset.sum_bij'
      (fun L _ ↦ (boundedEvenWalkStepEquiv hr).symm L)
      (fun x _ ↦ boundedEvenWalkStepEquiv hr x)
      (fun L _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨(Fintype.ofFinite _).complete _, Finset.mem_univ _⟩⟩)
      (fun _ _ ↦ (Fintype.ofFinite _).complete _)
      (fun L _ ↦ (boundedEvenWalkStepEquiv hr).apply_symm_apply L)
      (fun x _ ↦ (boundedEvenWalkStepEquiv hr).symm_apply_apply x)
      fun L _ ↦ ?_
    change MonoidAlgebra.single (L.1.map fun p ↦ Equiv.swap p.1 p.2).prod 1 =
      MonoidAlgebra.single
        ((((boundedEvenWalkStepEquiv hr).symm L).2.1.1.map fun q ↦ Equiv.swap q.1 q.2).prod *
          (List.ofFn fun s ↦ Equiv.swap
            (⟨(((boundedEvenWalkStepEquiv hr).symm L).2.2 s).1, by omega⟩ : Fin (2 * d))
            ⟨2 * r, by omega⟩).prod) 1
    have hback := congrArg (fun Y : BoundedEvenWalk d (r + 1) m ↦
      (Y.1.map fun p ↦ Equiv.swap p.1 p.2).prod) ((boundedEvenWalkStepEquiv hr).apply_symm_apply L)
    set x := (boundedEvenWalkStepEquiv hr).symm L
    have hfwd : ((boundedEvenWalkStepEquiv hr x).1.map fun p ↦ Equiv.swap p.1 p.2).prod =
        (x.2.1.1.map fun q ↦ Equiv.swap q.1 q.2).prod *
          (List.ofFn fun s ↦ Equiv.swap
            (⟨(x.2.2 s).1, by omega⟩ : Fin (2 * d)) ⟨2 * r, by omega⟩).prod := by
      change ((x.2.1.1 ++ List.ofFn fun s ↦ ((⟨(x.2.2 s).1, by omega⟩ : Fin (2 * d)),
        (⟨2 * r, by omega⟩ : Fin (2 * d)))).map
        fun p : Fin (2 * d) × Fin (2 * d) ↦ Equiv.swap p.1 p.2).prod = _
      rw [List.map_append, List.prod_append, List.map_ofFn]; rfl
    exact congrArg (MonoidAlgebra.single · (1 : ℂ)) (hback.symm.trans hfwd)

private noncomputable def prodPrefix (d : ℕ) :
    (r : ℕ) → r ≤ d → ℂ → MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))
  | 0, _, _ => 1
  | r + 1, hr, z =>
    prodPrefix d r (Nat.le_of_succ_le hr) z *
      (1 + z⁻¹ • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)

private lemma prodPrefix_eq_evenJucysMurphyProd (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ d • prodPrefix d d le_rfl z = evenJucysMurphyProd d z := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ d),
      z ^ r • prodPrefix d r hr z =
        (((List.finRange r).map fun k : Fin r ↦
          z • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) +
            Equiv.Perm.jucysMurphy ℂ ⟨2 * k.1, by omega⟩).prod) by
    simpa [evenJucysMurphyProd_def] using h d le_rfl
  intro r hr; induction r with
  | zero => simp [prodPrefix]
  | succ r ih =>
    dsimp only [prodPrefix]
    have hsmul_mul : (z ^ r * z) • (prodPrefix d r (Nat.le_of_succ_le hr) z *
          (1 + z⁻¹ • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)) =
        (z ^ r • prodPrefix d r (Nat.le_of_succ_le hr) z) *
          (z • (1 + z⁻¹ • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [pow_succ, hsmul_mul, ih (Nat.le_of_succ_le hr), List.finRange_succ_last, List.map_append,
      List.prod_append]
    congr 1
    · congr 1; ext k; simp [Fin.val_castSucc]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Fin.val_last, smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul]

private lemma prodPrefix_isUnit (d : ℕ) {z : ℂ} (hz : ((2 * d - 2 : ℕ) : ℝ) < ‖z‖) :
    ∀ (r : ℕ) (hr : r ≤ d), IsUnit (prodPrefix d r hr z)
  | 0, _ => by simp [prodPrefix]
  | r + 1, hr => by
    refine (prodPrefix_isUnit d hz r (Nat.le_of_succ_le hr)).mul
      (isUnit_of_isUnit_leftRegAlgHom ?_)
    have heq : 1 + leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
          (z⁻¹ • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩) =
        1 - leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
          ((-z⁻¹) • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩) := by
      rw [map_smul, map_smul, sub_eq_add_neg, ← neg_smul, neg_neg]
    rw [map_add, map_one, heq]
    exact isUnit_one_sub_of_norm_lt_one (norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one hz ⟨r, hr⟩)

private lemma evenJMHomog_commute_jucysMurphy (d : ℕ) (k : Fin (2 * d)) :
    ∀ (s : ℕ) (hs : s ≤ d) (m₀ : ℕ),
      Commute (evenJMHomog d s hs m₀) (Equiv.Perm.jucysMurphy ℂ k)
  | 0, _, m₀ => by simp [evenJMHomog]; split_ifs <;> simp
  | s + 1, hs, m₀ => by
    dsimp only [evenJMHomog]
    exact Commute.sum_left _ _ _ fun ab _ ↦
      (evenJMHomog_commute_jucysMurphy d k s (Nat.le_of_succ_le hs) ab.1).mul_left
        ((Equiv.Perm.commute_jucysMurphy ℂ _ _).pow_left _)

private lemma smul_pow_eq {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x : A) :
    ∀ n : ℕ, c ^ n • x ^ n = (c • x) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, ← smul_pow_eq c x n, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]

private lemma norm_pow_le_of_lt_one {A : Type*} [NormedRing A] (x : A) :
    ∀ n : ℕ, ‖x ^ n‖ ≤ max 1 ‖(1 : A)‖ * ‖x‖ ^ n
  | 0 => by simp
  | n + 1 => by
    have hpow : ‖x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
    refine hpow.trans (le_mul_of_one_le_left (pow_nonneg (norm_nonneg x) _) (le_max_left _ _))

private lemma summable_norm_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (c : ℂ) (x : A) (hx : ‖c • x‖ < 1) : Summable fun n : ℕ ↦ ‖c ^ n • x ^ n‖ := by
  have hs : Summable fun n : ℕ ↦ max 1 ‖(1 : A)‖ * ‖c • x‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left _
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [smul_pow_eq]
  exact norm_pow_le_of_lt_one (c • x) n

private lemma hasSum_mul_one_add_jucysMurphy {A : Type*} [NormedRing A] [CompleteSpace A]
    [NormedAlgebra ℂ A] (z : ℂ) (P J : A) (hP : IsUnit P) (hJ : ‖(-z⁻¹) • J‖ < 1)
    (a : ℕ → A) (ha : HasSum (fun m ↦ (-z⁻¹) ^ m • a m) (Ring.inverse P))
    (ha_norm : Summable fun m ↦ ‖(-z⁻¹) ^ m • a m‖)
    (hcomm : ∀ m, Commute (a m) J) :
    HasSum
      (fun m ↦ (-z⁻¹) ^ m • ∑ kl ∈ Finset.antidiagonal m, a kl.1 * J ^ kl.2)
      (Ring.inverse (P * (1 + z⁻¹ • J))) := by
  have hgeom : HasSum (fun n : ℕ ↦ (-z⁻¹) ^ n • J ^ n) (Ring.inverse (1 - (-z⁻¹) • J)) := by
    refine (hasSum_geom_series_inverse ((-z⁻¹) • J) hJ).congr_fun fun n ↦ ?_
    exact smul_pow_eq (-z⁻¹) J n
  have hgn : Summable fun n : ℕ ↦ ‖(-z⁻¹) ^ n • J ^ n‖ := summable_norm_smul_pow (-z⁻¹) J hJ
  have hsumm : Summable fun m : ℕ ↦ ∑ kl ∈ Finset.antidiagonal m,
      ((-z⁻¹) ^ kl.1 • J ^ kl.1) * ((-z⁻¹) ^ kl.2 • a kl.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hgn ha_norm).of_norm
  have hprod_eq : (∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal m,
      ((-z⁻¹) ^ kl.1 • J ^ kl.1) * ((-z⁻¹) ^ kl.2 • a kl.2)) =
      Ring.inverse (1 - (-z⁻¹) • J) * Ring.inverse P := by
    rw [← hgeom.tsum_eq, ← ha.tsum_eq]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgn ha_norm).symm
  have hhas : HasSum (fun m ↦ ∑ kl ∈ Finset.antidiagonal m,
      ((-z⁻¹) ^ kl.1 • J ^ kl.1) * ((-z⁻¹) ^ kl.2 • a kl.2))
      (Ring.inverse (1 - (-z⁻¹) • J) * Ring.inverse P) := hprod_eq ▸ hsumm.hasSum
  obtain ⟨u₁, hu₁⟩ := isUnit_one_sub_of_norm_lt_one hJ
  obtain ⟨u₂, hu₂⟩ := hP
  have h1T : 1 - (-z⁻¹) • J = 1 + z⁻¹ • J := by rw [neg_smul, sub_neg_eq_add]
  have hinv : Ring.inverse (P * (1 + z⁻¹ • J)) =
      Ring.inverse (1 - (-z⁻¹) • J) * Ring.inverse P := by
    rw [← h1T, ← hu₁, ← hu₂, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit,
      Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  rw [hinv]
  refine HasSum.congr_fun hhas fun m ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun p ↦ by simp [add_comm]) fun kl hkl ↦ ?_
  have hsum_eq : m = kl.1 + kl.2 := by have := Finset.mem_antidiagonal.mp hkl; omega
  dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
    add_comm kl.2 kl.1, ← hsum_eq]
  exact congrArg ((-z⁻¹) ^ m • ·) ((hcomm kl.1).pow_right kl.2).eq

private lemma summable_norm_evenJMHomog (d : ℕ) {z : ℂ} (hz : ((2 * d - 2 : ℕ) : ℝ) < ‖z‖)
    (r : ℕ) (hr : r ≤ d) :
    Summable fun m : ℕ ↦
      ‖(-z⁻¹) ^ m • leftRegAlgHom (Equiv.Perm (Fin (2 * d))) (evenJMHomog d r hr m)‖ := by
  induction r with
  | zero =>
    have hz_eq : (fun m : ℕ ↦
        ‖(-z⁻¹) ^ m • leftRegAlgHom (Equiv.Perm (Fin (2 * d))) (evenJMHomog d 0 hr m)‖) =
        fun m : ℕ ↦
          if m = 0 then
            ‖(1 : (Equiv.Perm (Fin (2 * d)) → ℂ) →L[ℂ] (Equiv.Perm (Fin (2 * d)) → ℂ))‖
          else 0 := by
      ext m; dsimp only [evenJMHomog]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [hz_eq]; exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp_all
  | succ r ih =>
    let φ := leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
    let Jφ := φ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)
    have hJ : ‖(-z⁻¹) • Jφ‖ < 1 := by
      change ‖(-z⁻¹) • φ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)‖ < 1
      rw [← map_smul]; exact norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one hz ⟨r, hr⟩
    let b : ℕ → ℝ := fun n ↦ ‖(-z⁻¹) ^ n • Jφ ^ n‖
    have hgn : Summable b := summable_norm_smul_pow (-z⁻¹) Jφ hJ
    let a : ℕ → ℝ := fun k ↦ ‖(-z⁻¹) ^ k • φ (evenJMHomog d r (Nat.le_of_succ_le hr) k)‖
    have ha : Summable a := ih (Nat.le_of_succ_le hr)
    have hmul : Summable fun x : ℕ × ℕ ↦ a x.1 * b x.2 :=
      ha.mul_of_nonneg hgn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hanti : Summable fun m : ℕ ↦ ∑ kl ∈ Finset.antidiagonal m, a kl.1 * b kl.2 :=
      summable_sum_mul_antidiagonal_of_summable_mul hmul
    refine hanti.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp only [evenJMHomog]
    rw [map_sum, Finset.smul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl ↦ ?_)
    have hsum_eq : m = kl.1 + kl.2 := by have := Finset.mem_antidiagonal.mp hkl; omega
    rw [hsum_eq, pow_add, ← smul_smul, map_mul, map_pow, ← Algebra.mul_smul_comm,
      ← Algebra.smul_mul_assoc]
    exact norm_mul_le _ _

private lemma hasSum_leftRegAlgHom_inv_prodPrefix (d : ℕ) {z : ℂ}
    (hz : ((2 * d - 2 : ℕ) : ℝ) < ‖z‖) :
    ∀ (r : ℕ) (hr : r ≤ d),
      HasSum (fun m : ℕ ↦ (-z⁻¹) ^ m •
          leftRegAlgHom (Equiv.Perm (Fin (2 * d))) (evenJMHomog d r hr m))
        (Ring.inverse (leftRegAlgHom (Equiv.Perm (Fin (2 * d))) (prodPrefix d r hr z)))
  | 0, _ => by
    simp only [prodPrefix, evenJMHomog, map_one, Ring.inverse_one]
    have hzero : (fun m : ℕ ↦ (-z⁻¹) ^ m •
        leftRegAlgHom (Equiv.Perm (Fin (2 * d))) (if m = 0 then (1 : MonoidAlgebra ℂ _) else 0)) =
        fun m : ℕ ↦ if m = 0 then 1 else 0 := by ext m; split_ifs with hm <;> simp [hm]
    rw [hzero]; exact hasSum_ite_eq 0 1
  | r + 1, hr => by
    have ih := hasSum_leftRegAlgHom_inv_prodPrefix d hz r (Nat.le_of_succ_le hr)
    let φ := leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
    have hJ_norm : ‖(-z⁻¹) • φ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)‖ < 1 := by
      rw [← map_smul]; exact norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one hz ⟨r, hr⟩
    have hstep := hasSum_mul_one_add_jucysMurphy z
      (φ (prodPrefix d r (Nat.le_of_succ_le hr) z))
      (φ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩))
      ((prodPrefix_isUnit d hz r (Nat.le_of_succ_le hr)).map φ.toMonoidHom)
      hJ_norm (fun m ↦ φ (evenJMHomog d r (Nat.le_of_succ_le hr) m)) ih
      (summable_norm_evenJMHomog d hz r (Nat.le_of_succ_le hr))
      (fun m ↦ (evenJMHomog_commute_jucysMurphy d ⟨2 * r, by omega⟩ r
        (Nat.le_of_succ_le hr) m).map φ)
    have hsum_eq : (fun m : ℕ ↦ (-z⁻¹) ^ m •
        φ (evenJMHomog d (r + 1) hr m)) =
        fun m : ℕ ↦ (-z⁻¹) ^ m • ∑ kl ∈ Finset.antidiagonal m,
          φ (evenJMHomog d r (Nat.le_of_succ_le hr) kl.1) *
            (φ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩)) ^ kl.2 := by
      ext m; dsimp only [evenJMHomog]; simp only [map_sum, map_mul, map_pow]
    change HasSum _ (Ring.inverse (φ (prodPrefix d r (Nat.le_of_succ_le hr) z *
      (1 + z⁻¹ • Equiv.Perm.jucysMurphy ℂ ⟨2 * r, by omega⟩))))
    rw [map_mul, map_add, map_one, map_smul]
    exact hsum_eq ▸ hstep

private lemma coeff_evenJMHomog_mul_hyperoctahedralIdempotent (d m : ℕ)
    (σ : Equiv.Perm (Fin (2 * d))) :
    ((2 ^ d * d.factorial : ℕ) : ℂ) *
      (evenJMHomog d d le_rfl m * hyperoctahedralIdempotent d).coeff σ =
      (Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧ L.length = m ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈
            hyperoctahedralPairSubgroup d } : ℂ) := by
  rw [evenJMHomog_eq_sum_boundedEvenWalk, Finset.sum_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.mul_sum]
  have hterm (L : BoundedEvenWalk d d m) :
      ((2 ^ d * d.factorial : ℕ) : ℂ) *
        (MonoidAlgebra.single ((L.1.map fun p : Fin (2 * d) × Fin (2 * d) ↦
            Equiv.swap p.1 p.2).prod) 1 *
          hyperoctahedralIdempotent d).coeff σ =
        if σ⁻¹ * (L.1.map fun p : Fin (2 * d) × Fin (2 * d) ↦
            Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d
        then (1 : ℂ) else 0 := by
    set g := (L.1.map fun p : Fin (2 * d) × Fin (2 * d) ↦ Equiv.swap p.1 p.2).prod
    have hcoeff : (MonoidAlgebra.single g (1 : ℂ) * hyperoctahedralIdempotent d).coeff σ =
        (hyperoctahedralIdempotent d).coeff (g⁻¹ * σ) := by
      rw [← coeff_single_one_mul g (g⁻¹ * σ), mul_inv_cancel_left]
    rw [hcoeff, coeff_hyperoctahedralIdempotent]
    by_cases hm : g⁻¹ * σ ∈ hyperoctahedralPairSubgroup d
    · have hm' : σ⁻¹ * g ∈ hyperoctahedralPairSubgroup d := by
        simpa [mul_inv_rev] using inv_mem hm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm' h,
        mul_inv_cancel₀ (two_pow_mul_factorial_ne_zero d)]
    · have hm' : σ⁻¹ * g ∉ hyperoctahedralPairSubgroup d := fun h ↦ hm (by
        simpa [mul_inv_rev] using inv_mem h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h hm',
        mul_zero]
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let e : { L : BoundedEvenWalk d d m //
      L ∈ (Fintype.ofFinite (BoundedEvenWalk d d m)).elems.filter
        (fun L : BoundedEvenWalk d d m ↦ σ⁻¹ * (L.1.map fun p ↦ Equiv.swap p.1 p.2).prod ∈
          hyperoctahedralPairSubgroup d) } ≃
      { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧ L.length = m ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } :=
    { toFun := fun L ↦
        ⟨L.1.1, L.1.2.1.1, L.1.2.2, (Finset.mem_filter.mp L.2).2⟩
      invFun := fun L ↦
        ⟨⟨L.1, ⟨⟨L.2.1, fun p _ ↦ p.2.2⟩, L.2.2.1⟩⟩,
          Finset.mem_filter.mpr ⟨(Fintype.ofFinite _).complete _, L.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

private lemma hasSum_orthoWeingartenComplex_natCast_raw {d N : ℕ} (hd : 1 ≤ d)
    (hN : 2 * d - 1 ≤ N) (σ : Equiv.Perm (Fin (2 * d))) :
    HasSum
      (fun m : ℕ ↦
        ((N : ℂ)⁻¹) ^ d * (-(N : ℂ)⁻¹) ^ m *
          (Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
            IsEvenMonotoneWalk L ∧ L.length = m ∧
              σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈
                hyperoctahedralPairSubgroup d } : ℂ))
      (orthoWeingartenComplex d (N : ℂ) σ) := by
  have hN_pos : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hz : ((2 * d - 2 : ℕ) : ℝ) < ‖(N : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast (by omega : 2 * d - 2 < N)
  let φ := leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
  have hhas_op := hasSum_leftRegAlgHom_inv_prodPrefix d hz d le_rfl
  have hhas_mul : HasSum
      (fun m : ℕ ↦
        ((-(N : ℂ)⁻¹) ^ m • φ (evenJMHomog d d le_rfl m)) * φ (hyperoctahedralIdempotent d))
      (Ring.inverse (φ (prodPrefix d d le_rfl (N : ℂ))) * φ (hyperoctahedralIdempotent d)) :=
    hhas_op.mul_right (φ (hyperoctahedralIdempotent d))
  have hhas_coeff := hhas_mul.map (evalCoeffCLM σ) (evalCoeffCLM σ).continuous
  have hhas_scaled := hhas_coeff.mul_left (((2 ^ d * d.factorial : ℕ) : ℂ) * ((N : ℂ)⁻¹) ^ d)
  have hrhs :
      ((2 ^ d * d.factorial : ℕ) : ℂ) * ((N : ℂ)⁻¹) ^ d *
          evalCoeffCLM σ
            (Ring.inverse (φ (prodPrefix d d le_rfl (N : ℂ))) * φ (hyperoctahedralIdempotent d)) =
        orthoWeingartenComplex d (N : ℂ) σ := by
    obtain ⟨u, hu⟩ := prodPrefix_isUnit d hz d le_rfl
    have hprod_eq : evenJucysMurphyProd d (N : ℂ) = (N : ℂ) ^ d • (u : MonoidAlgebra ℂ _) := by
      rw [hu, prodPrefix_eq_evenJucysMurphyProd d hN0]
    let cU : (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))))ˣ :=
      Units.map (algebraMap ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))))
        ((Ne.isUnit (pow_ne_zero d hN0)).unit)
    have hinv_alg : Ring.inverse (evenJucysMurphyProd d (N : ℂ)) =
        ((N : ℂ)⁻¹) ^ d • (u⁻¹ : (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))))ˣ).val := by
      have hmul_val : algebraMap ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) ((N : ℂ) ^ d) *
          (u : MonoidAlgebra ℂ _) = ((cU * u : (MonoidAlgebra ℂ _)ˣ) : MonoidAlgebra ℂ _) := by
        simp [cU]
      rw [hprod_eq, Algebra.smul_def, hmul_val, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
      have hcU_inv : ((cU⁻¹ : (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))))ˣ) :
          MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) =
          algebraMap ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) (((N : ℂ)⁻¹) ^ d) := by
        simp [cU, inv_pow]
      rw [hcU_inv, ← Algebra.commutes, ← Algebra.smul_def]
    have hinv_op :
        Ring.inverse (φ (prodPrefix d d le_rfl (N : ℂ))) = φ (u⁻¹).val := by
      have hmap_unit : φ (u : MonoidAlgebra ℂ _) =
          ((Units.map φ.toMonoidHom u : _) : (Equiv.Perm (Fin (2 * d)) → ℂ) →L[ℂ] _) := rfl
      rw [← hu, hmap_unit, Ring.inverse_unit]; rfl
    rw [hinv_op, ← map_mul, evalCoeffCLM_leftRegAlgHom,
      orthoWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul (Or.inr hz) σ, hinv_alg,
      Algebra.smul_mul_assoc, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hrhs] at hhas_scaled
  refine hhas_scaled.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  rw [Algebra.smul_mul_assoc, ← map_mul, ContinuousLinearMap.map_smul, evalCoeffCLM_leftRegAlgHom,
    ← coeff_evenJMHomog_mul_hyperoctahedralIdempotent d m σ]
  ring

private lemma walk_card_zero_of_lt {d m : ℕ} {σ : Equiv.Perm (Fin (2 * d))}
    (hm : m < d - cosetComponentCount σ) :
    Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
      IsEvenMonotoneWalk L ∧ L.length = m ∧
        σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } = 0 := by
  have hempty : IsEmpty { L : List (Fin (2 * d) × Fin (2 * d)) //
      IsEvenMonotoneWalk L ∧ L.length = m ∧
        σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } :=
    ⟨fun ⟨L, hwm, hlen, hmem⟩ ↦ by
  set ζ := σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod
  have hprod : σ * ζ = (L.map fun p ↦ Equiv.swap p.1 p.2).prod := by simp [ζ]
  have hlen_swap : (L.map fun p ↦ Equiv.swap p.1 p.2).length = m := by simp [hlen]
  have hle : d - cosetComponentCount σ ≤ m := by
    have hsub := sub_cosetComponentCount_prod_swap_mul_le (d := d)
      (L := L.map fun p ↦ Equiv.swap p.1 p.2) (fun τ hτ ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
        exact ⟨p.1, p.2, ((isEvenMonotoneWalk_iff L).mp hwm).1 p hp |>.1.ne, rfl⟩)
      (inv_mem hmem)
    rw [hlen_swap, ← hprod, mul_assoc, mul_inv_cancel, mul_one] at hsub
    exact hsub
  omega⟩
  exact @Nat.card_of_isEmpty _ hempty

/-- Convergent $1/N$ monotone-walk series expansion for `orthoWeingartenComplex d (N : ℂ) σ`
whenever $1 \le d$ and $2d - 1 \le N$. -/
theorem hasSum_orthoWeingartenComplex_natCast {d N : ℕ} (hd : 1 ≤ d) (hN : 2 * d - 1 ≤ N)
    (σ : Equiv.Perm (Fin (2 * d))) :
    HasSum
      (fun k : ℕ ↦
        ((-1 : ℂ) ^ (d - cosetComponentCount σ) /
          (N : ℂ) ^ (2 * d - cosetComponentCount σ)) *
          (((-1 : ℂ) ^ k * (orthoMonotoneWalkCount k σ : ℂ)) / (N : ℂ) ^ k))
      (orthoWeingartenComplex d (N : ℂ) σ) := by
  have hN_pos : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hz : ((2 * d - 2 : ℕ) : ℝ) < ‖(N : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast (by omega : 2 * d - 2 < N)
  have hraw := hasSum_orthoWeingartenComplex_natCast_raw hd hN σ
  set m₀ := d - cosetComponentCount σ
  have hκ_le : cosetComponentCount σ ≤ d := cosetComponentCount_le σ
  have hinj : Function.Injective (fun k : ℕ ↦ m₀ + k) := fun a b h ↦ by dsimp only at h; omega
  have hshift := (hinj.hasSum_iff fun m hm ↦ by
    have hlt : m < m₀ := by
      by_contra hge
      have hex : ∃ k : ℕ, m₀ + k = m := ⟨m - m₀, by omega⟩
      exact hm hex
    rw [walk_card_zero_of_lt hlt, Nat.cast_zero, mul_zero]).mpr hraw
  refine hshift.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_def]
  have hm_eq : d - cosetComponentCount σ + k = m₀ + k := rfl
  rw [orthoMonotoneWalkCount_def, hm_eq]
  have hsub_eq : 2 * d - cosetComponentCount σ = d + m₀ := by omega
  rw [hsub_eq, pow_add, pow_add, neg_pow, neg_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv]
  ring

private lemma summable_norm_walk_series (d N : ℕ) (hN : 4 * d ^ 2 + 1 ≤ N)
    (σ : Equiv.Perm (Fin (2 * d))) :
    Summable fun k : ℕ ↦
      ‖(-1 : ℂ) ^ k * (orthoMonotoneWalkCount k σ : ℂ) / (N : ℂ) ^ k‖ := by
  have hN_pos : 0 < N := by omega
  have hr : ((4 * d ^ 2 : ℕ) : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hN_pos)]; exact_mod_cast (by omega : 4 * d ^ 2 < N)
  have hs : Summable fun k : ℕ ↦
      ((4 * d ^ 2 : ℝ) ^ (d - cosetComponentCount σ)) * (((4 * d ^ 2 : ℕ) : ℝ) / (N : ℝ)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_pow, Complex.norm_natCast, orthoMonotoneWalkCount_def]
  have hle : (Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
      IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount σ + k ∧
        σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } : ℝ) ≤
      (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount σ) * ((4 * d ^ 2 : ℕ) : ℝ) ^ k := by
    let emb : { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount σ + k ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } →
        { L : List (Fin (2 * d) × Fin (2 * d)) //
          (IsEvenMonotoneWalk L ∧
            σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d) ∧
          L.length = d - cosetComponentCount σ + k } :=
      fun L ↦ ⟨L.1, ⟨L.2.1, L.2.2.2⟩, L.2.2.1⟩
    have hinj_emb : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x ↦ x.1) h)
    have hnat := card_walkSubtype_le d (d - cosetComponentCount σ + k)
      (fun L ↦ IsEvenMonotoneWalk L ∧
        σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d)
    have hnat' : Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount σ + k ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } ≤
        (4 * d ^ 2) ^ (d - cosetComponentCount σ + k) :=
      le_trans (Nat.card_le_card_of_injective emb hinj_emb) hnat
    have hreal : ((Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
        IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount σ + k ∧
          σ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } : ℕ) :
        ℝ) ≤ ((4 * d ^ 2 : ℕ) : ℝ) ^ (d - cosetComponentCount σ + k) := by
      exact_mod_cast hnat'
    refine hreal.trans_eq ?_
    rw [pow_add]; push_cast; ring
  rw [div_eq_mul_inv]
  calc (Nat.card _ : ℝ) * ((N : ℝ) ^ k)⁻¹
      ≤ ((4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount σ) * ((4 * d ^ 2 : ℕ) : ℝ) ^ k) *
          ((N : ℝ) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) k))
    _ = (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount σ) *
          (((4 * d ^ 2 : ℕ) : ℝ) / (N : ℝ)) ^ k := by
        rw [div_pow, div_eq_mul_inv]; push_cast; ring

/-- Bi-invariance of `orthoMonotoneWalkCount k` under `pairCosetType`: if `σ, τ` lie in the same
hyperoctahedral double coset, they have the same even monotone walk counts for every `k`. -/
theorem orthoMonotoneWalkCount_eq_of_pairCosetType_eq {d : ℕ} (k : ℕ)
    {σ τ : Equiv.Perm (Fin (2 * d))} (h : pairCosetType σ = pairCosetType τ) :
    orthoMonotoneWalkCount k σ = orthoMonotoneWalkCount k τ := by
  by_cases hd : d = 0
  · subst hd
    have hfin : Subsingleton (Fin (2 * 0)) := ⟨fun a _ ↦ Fin.elim0 a⟩
    rw [Subsingleton.elim σ τ]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have hκ : cosetComponentCount σ = cosetComponentCount τ :=
    cosetComponentCount_eq_of_pairCosetType_eq h
  suffices hstrong : ∀ m ≤ k, orthoMonotoneWalkCount m σ = orthoMonotoneWalkCount m τ from
    hstrong k le_rfl
  intro m hm_le
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hseries (N : ℕ) (hN : max (2 * d - 1) (4 * d ^ 2 + 1) ≤ N) :
        (∑' j : ℕ, (-1 : ℂ) ^ j * (orthoMonotoneWalkCount j σ : ℂ) / (N : ℂ) ^ j) =
        (∑' j : ℕ, (-1 : ℂ) ^ j * (orthoMonotoneWalkCount j τ : ℂ) / (N : ℂ) ^ j) := by
      have hN1 : 2 * d - 1 ≤ N := (le_max_left _ _).trans hN
      have hW_eq := orthoWeingartenComplex_eq_of_pairCosetType_eq (N : ℂ) h
      have hSσ := (hasSum_orthoWeingartenComplex_natCast hd1 hN1 σ).tsum_eq
      have hSτ := (hasSum_orthoWeingartenComplex_natCast hd1 hN1 τ).tsum_eq
      rw [← hSσ, ← hSτ, tsum_mul_left, tsum_mul_left, hκ] at hW_eq
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : ((-1 : ℂ) ^ (d - cosetComponentCount τ) /
          (N : ℂ) ^ (2 * d - cosetComponentCount τ)) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hN0)
      exact mul_left_cancel₀ hc0 hW_eq
    have htail_bound (ρ : Equiv.Perm (Fin (2 * d))) (N : ℕ) (hN : 8 * d ^ 2 + 1 ≤ N) :
        ‖(∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) ρ : ℂ) /
            (N : ℂ) ^ (j + 1))‖ ≤
          2 * (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) / (N : ℝ) := by
      have hN_pos : 0 < N := by omega
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hs := summable_norm_walk_series d N (by omega) ρ
      have hshift_summ : Summable fun j : ℕ ↦
          (-1 : ℂ) ^ (j + m + 1) *
            (orthoMonotoneWalkCount (j + m + 1) ρ : ℂ) / (N : ℂ) ^ (j + 1) := by
        have h1 := ((summable_nat_add_iff (m + 1)).mpr hs.of_norm).mul_left ((N : ℂ) ^ m)
        refine (h1.hasSum.congr_fun fun j ↦ ?_).summable
        have hN_pow : (N : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN_pos.ne')
        rw [show j + (m + 1) = j + m + 1 by omega,
          show (N : ℂ) ^ (j + m + 1) = (N : ℂ) ^ (j + 1) * (N : ℂ) ^ m by
            rw [← pow_add]; congr 1; omega,
          ← mul_div_assoc, mul_comm ((N : ℂ) ^ m), mul_div_mul_right _ _ hN_pow]
      have hnorm_sum : Summable fun j : ℕ ↦
          2 * (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) / (N : ℝ) *
            ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by
        have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
        exact hg.mul_left _
      have hle_j (j : ℕ) :
          ‖(-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) ρ : ℂ) /
              (N : ℂ) ^ (j + 1)‖ ≤
            (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) / (N : ℝ) *
              (1 / 2 : ℝ) ^ j := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
          orthoMonotoneWalkCount_def]
        let emb : { L : List (Fin (2 * d) × Fin (2 * d)) //
            IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount ρ + (j + m + 1) ∧
              ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } →
            { L : List (Fin (2 * d) × Fin (2 * d)) //
              (IsEvenMonotoneWalk L ∧
                ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d) ∧
              L.length = d - cosetComponentCount ρ + (j + m + 1) } :=
          fun L ↦ ⟨L.1, ⟨L.2.1, L.2.2.2⟩, L.2.2.1⟩
        have hinj_emb : Function.Injective emb := fun _ _ h ↦
          Subtype.ext (congrArg (fun x ↦ x.1) h)
        have hnat := card_walkSubtype_le d (d - cosetComponentCount ρ + (j + m + 1))
          (fun L ↦ IsEvenMonotoneWalk L ∧
            ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d)
        have hnat' : Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
            IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount ρ + (j + m + 1) ∧
              ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } ≤
            (4 * d ^ 2) ^ (d - cosetComponentCount ρ + m + 1 + j) := by
          have hsub := le_trans (Nat.card_le_card_of_injective emb hinj_emb) hnat
          exact hsub.trans_eq (congrArg (fun e ↦ (4 * d ^ 2) ^ e) (by omega))
        have hreal : ((Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
            IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount ρ + (j + m + 1) ∧
              ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } :
            ℕ) : ℝ) ≤ (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) *
            (4 * (d : ℝ) ^ 2) ^ j := by
          have hr' : ((Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
              IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount ρ + (j + m + 1) ∧
                ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈ hyperoctahedralPairSubgroup d } :
              ℕ) : ℝ) ≤ ((4 * d ^ 2 : ℕ) : ℝ) ^ (d - cosetComponentCount ρ + m + 1 + j) := by
            exact_mod_cast hnat'
          refine hr'.trans_eq ?_; rw [pow_add]; push_cast; ring
        have hratio : (4 * (d : ℝ) ^ 2) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by exact_mod_cast hN_pos) (by norm_num)]
          exact_mod_cast (by omega : (4 * d ^ 2) * 2 ≤ 1 * N)
        have hrat_pow : ((4 * (d : ℝ) ^ 2) / (N : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_left₀ (by positivity) hratio j
        calc (Nat.card { L : List (Fin (2 * d) × Fin (2 * d)) //
              IsEvenMonotoneWalk L ∧ L.length = d - cosetComponentCount ρ + (j + m + 1) ∧
                ρ⁻¹ * (L.map fun p ↦ Equiv.swap p.1 p.2).prod ∈
                  hyperoctahedralPairSubgroup d } : ℝ) / (N : ℝ) ^ (j + 1)
            ≤ ((4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) * (4 * (d : ℝ) ^ 2) ^ j) /
                ((N : ℝ) * (N : ℝ) ^ j) := by
              rw [pow_succ']
              exact div_le_div_of_nonneg_right hreal (by positivity)
          _ = ((4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) / (N : ℝ)) *
                ((4 * (d : ℝ) ^ 2) / (N : ℝ)) ^ j := by
              rw [div_pow, mul_div_mul_comm]
          _ ≤ ((4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1) / (N : ℝ)) *
                (1 / 2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left hrat_pow (by positivity)
      have hg_summ : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have htsum_le := (norm_tsum_le_tsum_norm hshift_summ.norm).trans
        (Summable.tsum_le_tsum hle_j hshift_summ.norm (hg_summ.mul_left _))
      refine htsum_le.trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    have hdiff_tendsto :
        Filter.Tendsto
          (fun N : ℕ ↦ (-1 : ℂ) ^ m * ((orthoMonotoneWalkCount m σ : ℂ) -
            (orthoMonotoneWalkCount m τ : ℂ)) +
            ((∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) σ : ℂ) /
                (N : ℂ) ^ (j + 1)) -
             (∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) τ : ℂ) /
                (N : ℂ) ^ (j + 1))))
          Filter.atTop (nhds ((-1 : ℂ) ^ m * ((orthoMonotoneWalkCount m σ : ℂ) -
            (orthoMonotoneWalkCount m τ : ℂ)))) := by
      have htail0 (ρ : Equiv.Perm (Fin (2 * d))) :
          Filter.Tendsto
            (fun N : ℕ ↦ ∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) *
              (orthoMonotoneWalkCount (j + m + 1) ρ : ℂ) / (N : ℂ) ^ (j + 1))
            Filter.atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.eventually_atTop.mpr ⟨8 * d ^ 2 + 1, fun N hN ↦ htail_bound ρ N hN⟩) ?_)
        have hconst : Filter.Tendsto
            (fun _ : ℕ ↦ 2 * (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1))
            Filter.atTop (nhds (2 * (4 * (d : ℝ) ^ 2) ^ (d - cosetComponentCount ρ + m + 1))) :=
          tendsto_const_nhds
        simpa using hconst.div_atTop tendsto_natCast_atTop_atTop
      have hsub := (htail0 σ).sub (htail0 τ)
      simpa using tendsto_const_nhds.add hsub
    have hev_zero : ∀ᶠ N : ℕ in Filter.atTop,
        (-1 : ℂ) ^ m * ((orthoMonotoneWalkCount m σ : ℂ) - (orthoMonotoneWalkCount m τ : ℂ)) +
          ((∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) σ : ℂ) /
              (N : ℂ) ^ (j + 1)) -
           (∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) τ : ℂ) /
              (N : ℂ) ^ (j + 1))) = 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨max (2 * d - 1) (8 * d ^ 2 + 1), fun N hN ↦ ?_⟩
      have hN_s : max (2 * d - 1) (4 * d ^ 2 + 1) ≤ N := max_le ((le_max_left _ _).trans hN)
        (by have := le_max_right (2 * d - 1) (8 * d ^ 2 + 1); omega)
      have hN_pos : 0 < N := by omega
      have hN_pow_ne : (N : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN_pos.ne')
      have hsσ := (summable_norm_walk_series d N
        (by have := le_max_right (2 * d - 1) (8 * d ^ 2 + 1); omega) σ).of_norm
      have hsτ := (summable_norm_walk_series d N
        (by have := le_max_right (2 * d - 1) (8 * d ^ 2 + 1); omega) τ).of_norm
      have hsplit (ρ : Equiv.Perm (Fin (2 * d))) (hsρ : Summable fun j : ℕ ↦
          (-1 : ℂ) ^ j * (orthoMonotoneWalkCount j ρ : ℂ) / (N : ℂ) ^ j) :
          (N : ℂ) ^ m * (∑' j : ℕ, (-1 : ℂ) ^ j * (orthoMonotoneWalkCount j ρ : ℂ) / (N : ℂ) ^ j) =
          (∑ j ∈ Finset.range m, (N : ℂ) ^ m *
            ((-1 : ℂ) ^ j * (orthoMonotoneWalkCount j ρ : ℂ) / (N : ℂ) ^ j)) +
          (-1 : ℂ) ^ m * (orthoMonotoneWalkCount m ρ : ℂ) +
          ∑' j : ℕ, (-1 : ℂ) ^ (j + m + 1) * (orthoMonotoneWalkCount (j + m + 1) ρ : ℂ) /
            (N : ℂ) ^ (j + 1) := by
        rw [← hsρ.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ, mul_add, mul_add]
        congr 1
        · congr 1
          · rw [Finset.mul_sum]
          · rw [mul_div_cancel₀ _ hN_pow_ne]
        · rw [← tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [show j + (m + 1) = j + m + 1 by omega,
            show (N : ℂ) ^ (j + m + 1) = (N : ℂ) ^ m * (N : ℂ) ^ (j + 1) by
              rw [← pow_add]; congr 1; omega,
            ← mul_div_assoc, mul_div_mul_left _ _ hN_pow_ne]
      have hsum_pref :
          (∑ j ∈ Finset.range m, (N : ℂ) ^ m *
            ((-1 : ℂ) ^ j * (orthoMonotoneWalkCount j σ : ℂ) / (N : ℂ) ^ j)) =
          ∑ j ∈ Finset.range m, (N : ℂ) ^ m *
            ((-1 : ℂ) ^ j * (orthoMonotoneWalkCount j τ : ℂ) / (N : ℂ) ^ j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hm_le)]
      have hmul := congrArg ((N : ℂ) ^ m * ·) (hseries N hN_s)
      rw [hsplit σ hsσ, hsplit τ hsτ, hsum_pref] at hmul
      linear_combination hmul
    have h0 : (-1 : ℂ) ^ m * ((orthoMonotoneWalkCount m σ : ℂ) -
        (orthoMonotoneWalkCount m τ : ℂ)) = 0 :=
      tendsto_nhds_unique hdiff_tendsto (Filter.Tendsto.congr' (hev_zero.mono fun _ h ↦ h.symm)
        tendsto_const_nhds)
    have hsub0 : (orthoMonotoneWalkCount m σ : ℂ) = (orthoMonotoneWalkCount m τ : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num)))
    exact_mod_cast hsub0

/-- Real-valued convergent $1/N$ monotone-walk expansion for
`orthoWeingartenComplex d (N : ℂ) σ`. -/
theorem hasSum_re_orthoWeingartenComplex_natCast {d N : ℕ} (hd : 1 ≤ d) (hN : 2 * d - 1 ≤ N)
    (σ : Equiv.Perm (Fin (2 * d))) :
    HasSum
      (fun k : ℕ ↦
        ((-1 : ℝ) ^ (d - cosetComponentCount σ) /
          (N : ℝ) ^ (2 * d - cosetComponentCount σ)) *
          (((-1 : ℝ) ^ k * (orthoMonotoneWalkCount k σ : ℝ)) / (N : ℝ) ^ k))
      (orthoWeingartenComplex d (N : ℂ) σ).re := by
  have h := (hasSum_orthoWeingartenComplex_natCast hd hN σ).map
    Complex.reCLM Complex.reCLM.continuous
  refine h.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  norm_cast

end Weingarten
