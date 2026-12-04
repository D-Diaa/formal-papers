module

public import PaperLib.Algebra.BiHomLie.UnshuffleCurry
public import PaperLib.Algebra.DifferentialGraded.Lie
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Nijenhuis–Richardson Graded Lie Algebra and Circle Product

This module constructs the Nijenhuis–Richardson circle composition `AlternatingMap.compNR` and
graded Lie bracket `AlternatingMap.bracketNR` of shifted degree `-1` on the graded `R`-module
`AlternatingCochain R M := ⨁ n : ℕ, M [⋀^Fin n]→ₗ[R] M` over an arbitrary commutative ring `R`.

## Main declarations

- `AlternatingMap.compNRSucc`, `AlternatingMap.compNR`, `AlternatingMap.toEndOfOne`:
  circle insertion of alternating maps and the `1`-ary endomorphism identification.
- `AlternatingMap.curryLeft_compNRSucc`, `AlternatingMap.curryLeft_compNR`:
  first-argument currying identities for `compNR`.
- `AlternatingMap.AlternatingCochain`, `AlternatingMap.alternatingCochainPiece`,
  `AlternatingMap.compNRDS`, `AlternatingMap.compNRDS_right_preLie`:
  total graded cochain space and the right pre-Lie identity.
- `AlternatingMap.bracketNR`, `AlternatingMap.isGradedLieAlgebra_bracketNR`:
  Nijenhuis–Richardson bracket and proof of `TauCeti.IsGradedLieAlgebra ... (-1)`.
-/

@[expose] public section

open scoped DirectSum

namespace AlternatingMap

open Equiv

universe u v w

section CompNR

variable {R : Type u} {M : Type v} {N : Type w}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Circle composition `K ∘_{NR} L` of alternating maps `K : M [⋀^Fin (k + 1)]→ₗ[R] M` and
`L : M [⋀^Fin l]→ₗ[R] M`, inserting `L` into the first slot of `K` and summing over
`(l, k)`-unshuffles. -/
noncomputable def compNRSucc {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) : M [⋀^Fin (l + k)]→ₗ[R] M :=
  (unshuffleAlternating ((curryLeft K).compAlternatingMap L)).domDomCongr finSumFinEquiv

theorem compNRSucc_def {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M) (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc K L =
      (unshuffleAlternating ((curryLeft K).compAlternatingMap L)).domDomCongr finSumFinEquiv :=
  rfl

@[simp]
theorem compNRSucc_apply {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M) (L : M [⋀^Fin l]→ₗ[R] M)
    (v : Fin (l + k) → M) :
    compNRSucc K L v =
      unshuffleAlternating ((curryLeft K).compAlternatingMap L) (v ∘ finSumFinEquiv) := rfl

end CompNR

section CompNRSuccLM

/-- Bilinear packaging of `compNRSucc`. -/
noncomputable def compNRSuccLM (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] (k l : ℕ) :
    (M [⋀^Fin (k + 1)]→ₗ[R] M) →ₗ[R] (M [⋀^Fin l]→ₗ[R] M) →ₗ[R] (M [⋀^Fin (l + k)]→ₗ[R] M) where
  toFun K :=
    { toFun := compNRSucc K
      map_add' := fun L₁ L₂ ↦ by
        ext v
        have h : (curryLeft K).compAlternatingMap (L₁ + L₂) =
            (curryLeft K).compAlternatingMap L₁ + (curryLeft K).compAlternatingMap L₂ := by
          ext u; simp
        change (unshuffleAlternatingLM (R := R) (M := M) (N := M)
            (Fin l) (Fin k) ((curryLeft K).compAlternatingMap (L₁ + L₂))) (v ∘ finSumFinEquiv) = _
        rw [h, map_add, add_apply]
        rfl
      map_smul' := fun c L ↦ by
        ext v
        have h : (curryLeft K).compAlternatingMap (c • L) =
            c • (curryLeft K).compAlternatingMap L := by
          ext u; simp
        change (unshuffleAlternatingLM (R := R) (M := M) (N := M)
            (Fin l) (Fin k) ((curryLeft K).compAlternatingMap (c • L))) (v ∘ finSumFinEquiv) = _
        rw [h, map_smul, smul_apply]
        rfl }
  map_add' K₁ K₂ := by
    ext L v
    have h : (curryLeft (K₁ + K₂)).compAlternatingMap L =
        (curryLeft K₁).compAlternatingMap L + (curryLeft K₂).compAlternatingMap L := by
      ext u; simp
    change (unshuffleAlternatingLM (R := R) (M := M) (N := M)
        (Fin l) (Fin k) ((curryLeft (K₁ + K₂)).compAlternatingMap L)) (v ∘ finSumFinEquiv) = _
    rw [h, map_add, add_apply]
    rfl
  map_smul' c K := by
    ext L v
    have h : (curryLeft (c • K)).compAlternatingMap L =
        c • (curryLeft K).compAlternatingMap L := by
      ext u; simp
    change (unshuffleAlternatingLM (R := R) (M := M) (N := M)
        (Fin l) (Fin k) ((curryLeft (c • K)).compAlternatingMap L)) (v ∘ finSumFinEquiv) = _
    rw [h, map_smul, smul_apply]
    rfl

end CompNRSuccLM

section CompNR

variable {R : Type u} {M : Type v} {N : Type w}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

@[simp]
theorem compNRSuccLM_apply {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M) (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSuccLM R M k l K L = compNRSucc K L := rfl

@[simp] theorem compNRSucc_zero_left {k l : ℕ} (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc (0 : M [⋀^Fin (k + 1)]→ₗ[R] M) L = 0 :=
  LinearMap.map_zero₂ (compNRSuccLM R M k l) L

@[simp] theorem compNRSucc_zero_right {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M) :
    compNRSucc K (0 : M [⋀^Fin l]→ₗ[R] M) = 0 :=
  (compNRSuccLM R M k l K).map_zero

@[simp] theorem compNRSucc_add_left {k l : ℕ} (K₁ K₂ : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc (K₁ + K₂) L = compNRSucc K₁ L + compNRSucc K₂ L :=
  LinearMap.map_add₂ (compNRSuccLM R M k l) K₁ K₂ L

@[simp] theorem compNRSucc_add_right {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L₁ L₂ : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc K (L₁ + L₂) = compNRSucc K L₁ + compNRSucc K L₂ :=
  (compNRSuccLM R M k l K).map_add L₁ L₂

@[simp] theorem compNRSucc_smul_left {k l : ℕ} (c : R) (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc (c • K) L = c • compNRSucc K L :=
  LinearMap.map_smul₂ (compNRSuccLM R M k l) c K L

@[simp] theorem compNRSucc_smul_right {k l : ℕ} (c : R) (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc K (c • L) = c • compNRSucc K L :=
  (compNRSuccLM R M k l K).map_smul c L

@[simp] theorem compNRSucc_neg_left {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc (-K) L = -compNRSucc K L :=
  LinearMap.map_neg₂ (compNRSuccLM R M k l) K L

@[simp] theorem compNRSucc_neg_right {k l : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) :
    compNRSucc K (-L) = -compNRSucc K L :=
  (compNRSuccLM R M k l K).map_neg L

/-- When `L` has arity `0`, `compNRSucc K L` evaluates `K` with `L ![]` in its first slot. -/
@[simp]
theorem compNRSucc_fin_zero_right {k : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin 0]→ₗ[R] M) :
    compNRSucc K L = (K.curryLeft (L ![])).domDomCongr (finCongr (Nat.zero_add k).symm) := by
  ext v
  simp only [compNRSucc_def, domDomCongr_apply]
  exact unshuffleAlternating_fin_zero_left ((curryLeft K).compAlternatingMap L) v

/-- When `K` has arity `1` (`k = 0`), `compNRSucc K L` postcomposes `L` by the linear map
`x ↦ K ![x]`. -/
theorem compNRSucc_fin_zero_left {l : ℕ} (K : M [⋀^Fin 1]→ₗ[R] M) (L : M [⋀^Fin l]→ₗ[R] M)
    (v : Fin (l + 0) → M) :
    compNRSucc K L v = K ![L v] := by
  simp only [compNRSucc, unshuffleAlternating_fin_zero_right,
    LinearMap.compAlternatingMap_apply, curryLeft_apply_apply]

/-- Functoriality of `compNRSucc` along a linear map `f : M →ₗ[R] N`. -/
theorem compNRSucc_compLinearMap {k l : ℕ} (f : M →ₗ[R] N)
    {K₁ : N [⋀^Fin (k + 1)]→ₗ[R] N} {K₀ : M [⋀^Fin (k + 1)]→ₗ[R] M}
    {L₁ : N [⋀^Fin l]→ₗ[R] N} {L₀ : M [⋀^Fin l]→ₗ[R] M}
    (hK : K₁.compLinearMap f = f.compAlternatingMap K₀)
    (hL : L₁.compLinearMap f = f.compAlternatingMap L₀) :
    (compNRSucc K₁ L₁).compLinearMap f = f.compAlternatingMap (compNRSucc K₀ L₀) := by
  ext v
  simp only [compNRSucc, compLinearMap_apply, domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    unshuffleAlternating_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp only [unshuffleSummand_mk, LinearMap.compAlternatingMap_apply, curryLeft_apply_apply,
    LinearMap.map_smul_of_tower]
  congr 1
  have hLu : L₁ (fun i ↦ f (v (finSumFinEquiv (σ (Sum.inl i))))) =
      f (L₀ ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl)) := by
    simpa [compLinearMap_apply, LinearMap.compAlternatingMap_apply] using
      congrArg (· ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl)) hL
  have hLcomp : L₁ (((fun i ↦ f (v i)) ∘ ⇑finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl) =
      L₁ (fun i ↦ f (v (finSumFinEquiv (σ (Sum.inl i))))) := rfl
  rw [hLcomp, hLu]
  have hKuv := congrArg (· (Matrix.vecCons (L₀ ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inl))
      ((v ∘ finSumFinEquiv) ∘ ⇑σ ∘ Sum.inr))) hK
  simp only [compLinearMap_apply, LinearMap.compAlternatingMap_apply] at hKuv
  convert hKuv using 2
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- First-argument currying of `compNRSucc` when `k = 0`. -/
theorem curryLeft_compNRSucc_zero_left {l : ℕ} (K : M [⋀^Fin 1]→ₗ[R] M)
    (L : M [⋀^Fin (l + 1)]→ₗ[R] M) (x : M) :
    (compNRSucc K L).curryLeft x = compNRSucc K (L.curryLeft x) := by
  ext v
  rw [curryLeft_apply_apply, compNRSucc_fin_zero_left, compNRSucc_fin_zero_left]
  rfl

/-- First-argument currying of `compNRSucc` when `K` has arity `k + 2` and `L` has arity
`l + 1`. -/
theorem curryLeft_compNRSucc {k l : ℕ} (K : M [⋀^Fin (k + 2)]→ₗ[R] M)
    (L : M [⋀^Fin (l + 1)]→ₗ[R] M) (x : M) :
    (compNRSucc K L).curryLeft x =
      (compNRSucc K (L.curryLeft x)).domDomCongr
          (finCongr (by omega : l + (k + 1) = (l + 1) + k)) +
        ((-1 : ℤˣ) ^ l) • compNRSucc (K.curryLeft x) L := by
  have hcur := curryLeft_unshuffleAlternating ((curryLeft K).compAlternatingMap L) x
  have h1 : ((curryLeft K).compAlternatingMap L).curryLeft x =
      (curryLeft K).compAlternatingMap (L.curryLeft x) := by
    ext u w; rfl
  have h2 : curryLeftCodomain ((curryLeft K).compAlternatingMap L) x =
      -((curryLeft (K.curryLeft x)).compAlternatingMap L) := by
    ext u w
    simp only [curryLeftCodomain_apply, LinearMap.compAlternatingMap_apply,
      curryLeft_apply_apply, _root_.neg_apply]
    have hsw := curryLeft_curryLeft_eq_neg K (L u) x
    simpa [curryLeft_apply_apply] using congrArg (· w) hsw
  rw [compNRSucc, hcur, h1, h2]
  have hneg : unshuffleAlternating (-((curryLeft (K.curryLeft x)).compAlternatingMap L)) =
      -unshuffleAlternating ((curryLeft (K.curryLeft x)).compAlternatingMap L) := by
    ext u
    have h0 : (unshuffleAlternatingLM (R := R) (M := M) (N := M) (Fin (l + 1))
        (Fin k) (-((curryLeft (K.curryLeft x)).compAlternatingMap L))) u =
        -(unshuffleAlternatingLM (R := R) (M := M) (N := M) (Fin (l + 1))
          (Fin k) ((curryLeft (K.curryLeft x)).compAlternatingMap L)) u := by
      rw [map_neg]; rfl
    exact h0
  rw [hneg]
  ext v
  simp only [add_apply, smul_apply, domDomCongr_apply, _root_.neg_apply, compNRSucc_apply]
  have hsgn : ((-1 : ℤˣ) ^ (l + 1)) •
      (-unshuffleAlternating ((curryLeft (K.curryLeft x)).compAlternatingMap L)
        (v ∘ finSumFinEquiv)) =
      ((-1 : ℤˣ) ^ l) •
        unshuffleAlternating ((curryLeft (K.curryLeft x)).compAlternatingMap L)
          (v ∘ finSumFinEquiv) := by
    rw [smul_neg, pow_succ, mul_comm ((-1 : ℤˣ) ^ l) (-1 : ℤˣ), mul_smul, Units.neg_smul,
      one_smul, neg_neg]
  rw [hsgn]

/-- Linear endomorphism corresponding to a `1`-ary alternating map `K : M [⋀^Fin 1]→ₗ[R] M`. -/
def toEndOfOne (K : M [⋀^Fin 1]→ₗ[R] M) : M →ₗ[R] M where
  toFun x := K ![x]
  map_add' x y := by
    have h := K.map_update_add (fun _ ↦ 0) 0 x y
    have h0 : Function.update (fun _ : Fin 1 ↦ (0 : M)) 0 (x + y) = ![x + y] := by
      ext i; fin_cases i; simp
    have hx : Function.update (fun _ : Fin 1 ↦ (0 : M)) 0 x = ![x] := by
      ext i; fin_cases i; simp
    have hy : Function.update (fun _ : Fin 1 ↦ (0 : M)) 0 y = ![y] := by
      ext i; fin_cases i; simp
    simpa only [h0, hx, hy] using h
  map_smul' c x := by
    have h := K.map_update_smul (fun _ ↦ 0) 0 c x
    have h0 : Function.update (fun _ : Fin 1 ↦ (0 : M)) 0 (c • x) = ![c • x] := by
      ext i; fin_cases i; simp
    have hx : Function.update (fun _ : Fin 1 ↦ (0 : M)) 0 x = ![x] := by
      ext i; fin_cases i; simp
    simpa only [h0, hx, RingHom.id_apply] using h

@[simp]
theorem toEndOfOne_apply (K : M [⋀^Fin 1]→ₗ[R] M) (x : M) : toEndOfOne K x = K ![x] := rfl

@[simp]
theorem toEndOfOne_compAlternatingMap {l : ℕ} (K : M [⋀^Fin 1]→ₗ[R] M)
    (L : M [⋀^Fin l]→ₗ[R] M) (v : Fin l → M) :
    ((toEndOfOne K).compAlternatingMap L) v = K ![L v] := rfl

theorem compNRSucc_fin_zero_left_assoc {q r : ℕ} (K : M [⋀^Fin 1]→ₗ[R] M)
    (L : M [⋀^Fin (q + 1)]→ₗ[R] M) (P : M [⋀^Fin r]→ₗ[R] M) :
    (compNRSucc K (compNRSucc L P)).domDomCongr
        (finCongr (by omega : (r + q) + 0 = r + (q + 0))) =
      compNRSucc ((compNRSucc K L).domDomCongr (finCongr (Nat.add_zero (q + 1)).symm)) P := by
  ext v
  simp only [domDomCongr_apply, compNRSucc_fin_zero_left, compNRSucc_apply]
  have h1 :
      (curryLeft ((compNRSucc K L).domDomCongr
        (finCongr (Nat.add_zero (q + 1)).symm))).compAlternatingMap P =
      (LinearMap.compAlternatingMapₗ R (toEndOfOne K)).compAlternatingMap
        ((curryLeft L).compAlternatingMap P) := by
    ext u w
    simp only [LinearMap.compAlternatingMap_apply, curryLeft_apply_apply, domDomCongr_apply,
      compNRSucc_fin_zero_left, LinearMap.compAlternatingMapₗ_apply, toEndOfOne_apply]
    rfl
  have h2 := congrArg (fun g ↦ g (v ∘ finSumFinEquiv))
    (compAlternatingMap_unshuffleAlternating (toEndOfOne K) ((curryLeft L).compAlternatingMap P))
  dsimp only [LinearMap.compAlternatingMap_apply, toEndOfOne_apply] at h2
  have hv : (v ∘ ⇑(finCongr (by omega : (r + q) + 0 = r + (q + 0)))) = v :=
    funext fun i ↦ congrArg v (Fin.ext (by simp))
  rw [hv, h2, ← h1]

/-- Total Nijenhuis–Richardson circle composition `K ∘_{NR} L` on homogeneous alternating maps
of arbitrary arities `p, q : ℕ` (vanishing when `p = 0`). -/
noncomputable def compNR : (p q : ℕ) →
    (M [⋀^Fin p]→ₗ[R] M) →ₗ[R] (M [⋀^Fin q]→ₗ[R] M) →ₗ[R]
      (M [⋀^Fin (p + q - 1)]→ₗ[R] M)
  | 0, _ => 0
  | k + 1, q =>
    { toFun := fun K ↦
        { toFun := fun L ↦
            (compNRSucc K L).domDomCongr (finCongr (by omega : q + k = k + 1 + q - 1))
          map_add' := fun L₁ L₂ ↦ by ext v; simp
          map_smul' := fun c L ↦ by ext v; simp }
      map_add' := fun K₁ K₂ ↦ by ext L v; simp
      map_smul' := fun c K ↦ by ext L v; simp }

@[simp]
theorem compNR_zero_left (q : ℕ) (K : M [⋀^Fin 0]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) :
    compNR 0 q K L = 0 := rfl

private lemma compNR_zero_of_zero {p q : ℕ} (L : M [⋀^Fin q]→ₗ[R] M) :
    compNR p q (0 : M [⋀^Fin p]→ₗ[R] M) L = 0 :=
  LinearMap.map_zero₂ (compNR p q) L

@[simp]
private lemma compNR_of_zero_right {p q : ℕ} (K : M [⋀^Fin p]→ₗ[R] M) :
    compNR p q K (0 : M [⋀^Fin q]→ₗ[R] M) = 0 :=
  (compNR p q K).map_zero

@[simp]
theorem compNR_succ_left (k q : ℕ) (K : M [⋀^Fin (k + 1)]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) :
    compNR (k + 1) q K L =
      (compNRSucc K L).domDomCongr (finCongr (by omega : q + k = k + 1 + q - 1)) := rfl

theorem compNR_one_left (q : ℕ) (K : M [⋀^Fin 1]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M)
    (v : Fin (1 + q - 1) → M) :
    compNR 1 q K L v = K ![L (v ∘ finCongr (by omega : q = 1 + q - 1))] := by
  simp only [compNR_succ_left, domDomCongr_apply, compNRSucc_fin_zero_left]

omit [AddCommGroup M] in
private lemma comp_finCongr {a b c : ℕ} (h1 : b = a) (h2 : c = b) (u : Fin a → M) :
    (u ∘ finCongr h1) ∘ finCongr h2 = u ∘ finCongr (h2.trans h1) := rfl

omit [AddCommGroup M] in
private lemma vecCons_comp_finCongr {a b c : ℕ} (h1 : a = b + 1) (h2 : c = b)
    (h3 : a = c + 1) (x : M) (w : Fin b → M) :
    Matrix.vecCons x w ∘ finCongr h1 = Matrix.vecCons x (w ∘ finCongr h2) ∘ finCongr h3 := by
  subst h2; subst h1; rfl

private lemma negOnePow_natCast (n : ℕ) : (n : ℤ).negOnePow = (-1 : ℤˣ) ^ n := by
  induction n with
  | zero => simp
  | succ m hm => rw [Nat.cast_succ, Int.negOnePow_succ, hm, pow_succ', neg_mul, one_mul]

private lemma compNR_domDomCongr_eq {p q p' : ℕ} (hp : p = p')
    (K : M [⋀^Fin p]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) (v : Fin (p' + q - 1) → M) :
    compNR p' q (K.domDomCongr (finCongr hp)) L v =
      compNR p q K L (v ∘ finCongr (by omega : p + q - 1 = p' + q - 1)) := by
  subst hp
  simp

private lemma compNR_domDomCongr_right_eq {p q q' : ℕ} (hq : q = q')
    (K : M [⋀^Fin p]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) (v : Fin (p + q' - 1) → M) :
    compNR p q' K (L.domDomCongr (finCongr hq)) v =
      compNR p q K L (v ∘ finCongr (by omega : p + q - 1 = p + q' - 1)) := by
  subst hq
  simp

private lemma curryLeft_domDomCongr' {n m : ℕ} (h : n + 1 = m + 1)
    (K : M [⋀^Fin (n + 1)]→ₗ[R] M) (x : M) :
    (K.domDomCongr (finCongr h)).curryLeft x =
      (K.curryLeft x).domDomCongr (finCongr (by omega : n = m)) := by
  have hnm : n = m := by omega
  subst hnm; simp

theorem compNR_one_left_assoc (q r : ℕ) (hq : 1 ≤ q ∨ 1 ≤ r)
    (K : M [⋀^Fin 1]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) (P : M [⋀^Fin r]→ₗ[R] M) :
    (compNR 1 (q + r - 1) K (compNR q r L P)).domDomCongr
        (finCongr (by omega : 1 + (q + r - 1) - 1 = (1 + q - 1) + r - 1)) =
      compNR (1 + q - 1) r (compNR 1 q K L) P := by
  rcases q with _ | q'
  · have hr : 1 ≤ r := hq.resolve_left (by omega)
    ext v
    simp [compNR_zero_left]
  · ext v
    have hL1 : compNR 1 (q' + 1) K L =
        ((toEndOfOne K).compAlternatingMap L).domDomCongr
          (finCongr (by omega : q' + 1 = 1 + (q' + 1) - 1)) := by
      ext u
      simp only [domDomCongr_apply, compNR_one_left, toEndOfOne_compAlternatingMap]
    have hR : compNR (1 + (q' + 1) - 1) r (compNR 1 (q' + 1) K L) P v =
        compNR (q' + 1) r ((toEndOfOne K).compAlternatingMap L) P
          (v ∘ finCongr (by omega : q' + 1 + r - 1 = (1 + (q' + 1) - 1) + r - 1)) := by
      rw [hL1, compNR_domDomCongr_eq]
    rw [domDomCongr_apply, hR, compNR_one_left, compNR_succ_left, compNR_succ_left,
      domDomCongr_apply, domDomCongr_apply, compNRSucc_apply, compNRSucc_apply]
    have hpre : (curryLeft ((toEndOfOne K).compAlternatingMap L)).compAlternatingMap P =
        (LinearMap.compAlternatingMapₗ R (toEndOfOne K)).compAlternatingMap
          ((curryLeft L).compAlternatingMap P) := by
      ext u w; rfl
    rw [hpre]
    have h2 := congrArg (fun g ↦ g
        (((v ∘ finCongr (by omega : q' + 1 + r - 1 = (1 + (q' + 1) - 1) + r - 1)) ∘
            finCongr (by omega : r + q' = q' + 1 + r - 1)) ∘ finSumFinEquiv))
      (compAlternatingMap_unshuffleAlternating (toEndOfOne K) ((curryLeft L).compAlternatingMap P))
    simp only [LinearMap.compAlternatingMap_apply, toEndOfOne_apply] at h2
    rw [← h2]
    refine congrArg (fun x ↦ K ![unshuffleAlternating ((curryLeft L).compAlternatingMap P) x]) ?_
    ext i
    rfl

theorem curryLeft_compNR_zero_right {k : ℕ} (K : M [⋀^Fin (k + 1)]→ₗ[R] M)
    (L : M [⋀^Fin 0]→ₗ[R] M) :
    compNR (k + 1) 0 K L =
      (K.curryLeft (L ![])).domDomCongr (finCongr (by omega : k = k + 1 + 0 - 1)) := by
  ext v
  simp only [compNR_succ_left, domDomCongr_apply, compNRSucc_fin_zero_right]
  rfl

theorem curryLeft_compNR {k l : ℕ} (K : M [⋀^Fin (k + 2)]→ₗ[R] M)
    (L : M [⋀^Fin (l + 1)]→ₗ[R] M) (x : M) :
    ((compNR (k + 2) (l + 1) K L).domDomCongr
        (finCongr (by omega : k + 2 + (l + 1) - 1 = (k + l + 1) + 1))).curryLeft x =
      (compNR (k + 2) l K (L.curryLeft x)).domDomCongr
          (finCongr (by omega : (k + 2) + l - 1 = k + l + 1)) +
        ((-1 : ℤˣ) ^ l) •
          (compNR (k + 1) (l + 1) (K.curryLeft x) L).domDomCongr
            (finCongr (by omega : (k + 1) + (l + 1) - 1 = k + l + 1)) := by
  ext v
  have hcur := congrArg (fun g ↦ g (v ∘ finCongr (by omega : (l + 1) + k = k + l + 1)))
    (curryLeft_compNRSucc K L x)
  simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply,
    compNR_succ_left] at hcur ⊢
  rw [show (Matrix.vecCons x v ∘ ⇑(finCongr (by omega : k + 2 + (l + 1) - 1 = (k + l + 1) + 1))) ∘
      ⇑(finCongr (by omega : (l + 1) + (k + 1) = k + 2 + (l + 1) - 1)) =
      Matrix.vecCons x (v ∘ ⇑(finCongr (by omega : (l + 1) + k = k + l + 1))) from by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl]
  rw [hcur]
  rfl

private lemma compNR_right_preLie_zero_right {k r : ℕ}
    (K : M [⋀^Fin (k + 2)]→ₗ[R] M) (L : M [⋀^Fin (r + 1)]→ₗ[R] M) (P : M [⋀^Fin 0]→ₗ[R] M)
    (v : Fin (k + r + 1) → M) :
    compNR (k + r + 2) 0
          ((compNR (k + 2) (r + 1) K L).domDomCongr
            (finCongr (by omega : k + 2 + (r + 1) - 1 = k + r + 2))) P
          (v ∘ finCongr (by omega : k + r + 2 + 0 - 1 = k + r + 1)) -
        compNR (k + 2) r K (compNR (r + 1) 0 L P)
          (v ∘ finCongr (by omega : k + 2 + r - 1 = k + r + 1)) =
      ((-1 : ℤˣ) ^ r) •
        compNR (k + 1) (r + 1)
            ((compNR (k + 2) 0 K P).domDomCongr (finCongr (by omega : k + 2 + 0 - 1 = k + 1))) L
          (v ∘ finCongr (by omega : k + 1 + (r + 1) - 1 = k + r + 1)) := by
  have hL := curryLeft_compNR_zero_right
    ((compNR (k + 2) (r + 1) K L).domDomCongr
      (finCongr (by omega : k + 2 + (r + 1) - 1 = k + r + 2))) P
  have hP := curryLeft_compNR_zero_right K P
  have hCur := curryLeft_compNR K L (P ![])
  have h1 : compNR (k + r + 2) 0
        ((compNR (k + 2) (r + 1) K L).domDomCongr
          (finCongr (by omega : k + 2 + (r + 1) - 1 = k + r + 2))) P
        (v ∘ finCongr (by omega : k + r + 2 + 0 - 1 = k + r + 1)) =
      (((compNR (k + 2) (r + 1) K L).domDomCongr
          (finCongr (by omega : k + 2 + (r + 1) - 1 = (k + r + 1) + 1))).curryLeft (P ![]))
        v := by
    rw [hL, domDomCongr_apply]
    simp only [curryLeft_apply_apply, domDomCongr_apply]
    rfl
  have h2 : compNR (k + 2) r K (compNR (r + 1) 0 L P)
        (v ∘ finCongr (by omega : k + 2 + r - 1 = k + r + 1)) =
      compNR (k + 2) r K (L.curryLeft (P ![]))
        (v ∘ finCongr (by omega : k + 2 + r - 1 = k + r + 1)) := by
    rw [curryLeft_compNR_zero_right, compNR_domDomCongr_right_eq]
    rfl
  have h3 : compNR (k + 1) (r + 1)
        ((compNR (k + 2) 0 K P).domDomCongr (finCongr (by omega : k + 2 + 0 - 1 = k + 1))) L
        (v ∘ finCongr (by omega : k + 1 + (r + 1) - 1 = k + r + 1)) =
      compNR (k + 1) (r + 1) (K.curryLeft (P ![])) L
        (v ∘ finCongr (by omega : k + 1 + (r + 1) - 1 = k + r + 1)) := by
    have hP' : (compNR (k + 2) 0 K P).domDomCongr (finCongr (by omega : k + 2 + 0 - 1 = k + 1)) =
        K.curryLeft (P ![]) := by
      rw [hP]; ext u; simp
    rw [hP']
  rw [h1, h2, h3]
  have hv := congrArg (fun g ↦ g v) hCur
  simp only [add_apply, smul_apply, domDomCongr_apply] at hv
  rw [hv]
  exact add_sub_cancel_left _ _

private abbrev RightPreLieSucc (k l' r' : ℕ) (K : M [⋀^Fin (k + 2)]→ₗ[R] M)
    (L : M [⋀^Fin (l' + 1)]→ₗ[R] M) (P : M [⋀^Fin (r' + 1)]→ₗ[R] M)
    (v : Fin (k + l' + r' + 2) → M) : Prop :=
  compNR (k + l' + 2) (r' + 1)
        ((compNR (k + 2) (l' + 1) K L).domDomCongr
          (finCongr (by omega : k + 2 + (l' + 1) - 1 = k + l' + 2))) P
        (v ∘ finCongr (by omega : (k + l' + 2) + (r' + 1) - 1 = k + l' + r' + 2)) -
      compNR (k + 2) (l' + r' + 1) K
        ((compNR (l' + 1) (r' + 1) L P).domDomCongr
          (finCongr (by omega : l' + 1 + (r' + 1) - 1 = l' + r' + 1)))
        (v ∘ finCongr (by omega : k + 2 + (l' + r' + 1) - 1 = k + l' + r' + 2)) =
    ((-1 : ℤˣ) ^ (l' * r')) •
      (compNR (k + r' + 2) (l' + 1)
          ((compNR (k + 2) (r' + 1) K P).domDomCongr
            (finCongr (by omega : k + 2 + (r' + 1) - 1 = k + r' + 2))) L
          (v ∘ finCongr (by omega : (k + r' + 2) + (l' + 1) - 1 = k + l' + r' + 2)) -
        compNR (k + 2) (r' + l' + 1) K
          ((compNR (r' + 1) (l' + 1) P L).domDomCongr
            (finCongr (by omega : r' + 1 + (l' + 1) - 1 = r' + l' + 1)))
          (v ∘ finCongr (by omega : k + 2 + (r' + l' + 1) - 1 = k + l' + r' + 2)))

private lemma curryLeft_compNR_assoc_split {k l₀ r₀ : ℕ}
    (A : M [⋀^Fin (k + 2)]→ₗ[R] M) (B : M [⋀^Fin (l₀ + 1)]→ₗ[R] M)
    (C : M [⋀^Fin (r₀ + 1)]→ₗ[R] M) (x : M) (u : Fin (k + l₀ + r₀ + 1) → M) :
    ((compNR (k + l₀ + 2) (r₀ + 1)
          ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
            (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))) C).domDomCongr
        (finCongr (by omega : k + l₀ + 2 + (r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1)) -
      (compNR (k + 2) (l₀ + r₀ + 1) A
          ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
            (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))).domDomCongr
        (finCongr (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1))).curryLeft x u =
      (compNR (k + l₀ + 2) r₀
          ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
            (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))) (C.curryLeft x)
          (u ∘ finCongr (by omega : k + l₀ + 2 + r₀ - 1 = k + l₀ + r₀ + 1)) -
        compNR (k + 2) (l₀ + r₀) A
          ((compNR (l₀ + 1) r₀ B (C.curryLeft x)).domDomCongr
            (finCongr (by omega : l₀ + 1 + r₀ - 1 = l₀ + r₀)))
          (u ∘ finCongr (by omega : k + 2 + (l₀ + r₀) - 1 = k + l₀ + r₀ + 1))) +
      ((-1 : ℤˣ) ^ r₀) •
        (compNR (k + l₀ + 1) (r₀ + 1)
            ((compNR (k + 2) l₀ A (B.curryLeft x)).domDomCongr
              (finCongr (by omega : k + 2 + l₀ - 1 = k + l₀ + 1))) C
            (u ∘ finCongr (by omega : k + l₀ + 1 + (r₀ + 1) - 1 = k + l₀ + r₀ + 1)) -
          compNR (k + 2) (l₀ + r₀) A
            ((compNR l₀ (r₀ + 1) (B.curryLeft x) C).domDomCongr
              (finCongr (by omega : l₀ + (r₀ + 1) - 1 = l₀ + r₀)))
            (u ∘ finCongr (by omega : k + 2 + (l₀ + r₀) - 1 = k + l₀ + r₀ + 1))) +
      ((-1 : ℤˣ) ^ (l₀ + r₀)) •
        (compNR (k + l₀ + 1) (r₀ + 1)
            ((compNR (k + 1) (l₀ + 1) (A.curryLeft x) B).domDomCongr
              (finCongr (by omega : k + 1 + (l₀ + 1) - 1 = k + l₀ + 1))) C
            (u ∘ finCongr (by omega : k + l₀ + 1 + (r₀ + 1) - 1 = k + l₀ + r₀ + 1)) -
          compNR (k + 1) (l₀ + r₀ + 1) (A.curryLeft x)
            ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
              (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))
            (u ∘ finCongr (by omega : k + 1 + (l₀ + r₀ + 1) - 1 = k + l₀ + r₀ + 1))) := by
  rw [show ∀ (F G : M [⋀^Fin ((k + l₀ + r₀ + 1) + 1)]→ₗ[R] M),
      (F - G).curryLeft x u = F.curryLeft x u - G.curryLeft x u from fun _ _ ↦ rfl]
  have hcAB := curryLeft_compNR A B x
  have ha1 := congrArg (fun g ↦ g u) (curryLeft_compNR
    ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
      (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))) C x)
  have ha2 := congrArg (fun g ↦ g (u ∘ finCongr (by omega : k + (l₀ + r₀) + 1 = k + l₀ + r₀ + 1)))
    (curryLeft_compNR A
      ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
        (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1))) x)
  simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply] at ha1 ha2
  have hAB_cur : ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
        (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))).curryLeft x =
      (compNR (k + 2) l₀ A (B.curryLeft x)).domDomCongr
          (finCongr (by omega : k + 2 + l₀ - 1 = k + l₀ + 1)) +
      ((-1 : ℤˣ) ^ l₀) •
        (compNR (k + 1) (l₀ + 1) (A.curryLeft x) B).domDomCongr
          (finCongr (by omega : k + 1 + (l₀ + 1) - 1 = k + l₀ + 1)) := by
    ext z
    have hz := congrArg (fun g ↦ g (z ∘ finCongr (by omega : k + l₀ + 1 = k + l₀ + 1))) hcAB
    simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply] at hz ⊢
    exact hz
  have hBC_cur : ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
        (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1))).curryLeft x =
      (compNR (l₀ + 1) r₀ B (C.curryLeft x)).domDomCongr
          (finCongr (by omega : l₀ + 1 + r₀ - 1 = l₀ + r₀)) +
      ((-1 : ℤˣ) ^ r₀) •
        (compNR l₀ (r₀ + 1) (B.curryLeft x) C).domDomCongr
          (finCongr (by omega : l₀ + (r₀ + 1) - 1 = l₀ + r₀)) := by
    rcases l₀ with _ | l''
    · ext z
      have hb1 := compNR_one_left (r₀ + 1) B C
        (Matrix.vecCons x z ∘ finCongr (by omega : 0 + 1 + (r₀ + 1) - 1 = (0 + r₀).succ))
      have hb2 := compNR_one_left r₀ B (C.curryLeft x)
        (z ∘ finCongr (by omega : 0 + 1 + r₀ - 1 = 0 + r₀))
      simp only [add_apply, smul_apply, domDomCongr_apply, curryLeft_apply_apply,
        compNR_zero_left, zero_apply, smul_zero, add_zero]
      change compNR 1 (r₀ + 1) B C _ = compNR 1 r₀ B (C.curryLeft x) _
      rw [hb1, hb2]
      apply congrArg B; ext j; fin_cases j
      simp only [Matrix.cons_val_fin_one, curryLeft_apply_apply]
      apply congrArg C; funext ⟨i, hi⟩; cases i <;> rfl
    · have hbc := curryLeft_compNR B C x
      ext z
      have hbz := congrArg
        (fun g ↦ g (z ∘ finCongr (by omega : l'' + r₀ + 1 = (l'' + 1) + r₀))) hbc
      simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply] at hbz ⊢
      have hL_eq : compNR (l'' + 1 + 1) (r₀ + 1) B C
            (Matrix.vecCons x z ∘
              ⇑(finCongr (by omega : l'' + 1 + 1 + (r₀ + 1) - 1 = (l'' + 1 + r₀).succ))) =
          compNR (l'' + 2) (r₀ + 1) B C
            (Matrix.vecCons x (z ∘ ⇑(finCongr (by omega : l'' + r₀ + 1 = (l'' + 1) + r₀))) ∘
              ⇑(finCongr (by omega : l'' + 2 + (r₀ + 1) - 1 = (l'' + r₀ + 1) + 1))) := by
        change compNR (l'' + 2) (r₀ + 1) B C _ = compNR (l'' + 2) (r₀ + 1) B C _
        congr 1; funext ⟨i, hi⟩; cases i <;> rfl
      have hR1 : compNR (l'' + 1 + 1) r₀ B (C.curryLeft x)
            (z ∘ ⇑(finCongr (by omega : l'' + 1 + 1 + r₀ - 1 = (l'' + 1) + r₀))) =
          compNR (l'' + 2) r₀ B (C.curryLeft x)
            ((z ∘ ⇑(finCongr (by omega : l'' + r₀ + 1 = (l'' + 1) + r₀))) ∘
              ⇑(finCongr (by omega : l'' + 2 + r₀ - 1 = l'' + r₀ + 1))) := rfl
      have hR2 : compNR (l'' + 1) (r₀ + 1) (B.curryLeft x) C
            (z ∘ ⇑(finCongr (by omega : l'' + 1 + (r₀ + 1) - 1 = (l'' + 1) + r₀))) =
          compNR (l'' + 1) (r₀ + 1) (B.curryLeft x) C
            ((z ∘ ⇑(finCongr (by omega : l'' + r₀ + 1 = (l'' + 1) + r₀))) ∘
              ⇑(finCongr (by omega : l'' + 1 + (r₀ + 1) - 1 = l'' + r₀ + 1))) := rfl
      rw [hL_eq, hR1, hR2, hbz]
  have ha1' : ((compNR (k + l₀ + 2) (r₀ + 1)
          ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
            (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))) C).domDomCongr
        (finCongr (by omega : k + l₀ + 2 + (r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1))).curryLeft x u =
      compNR (k + l₀ + 2) r₀ ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
            (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2)))
          (C.curryLeft x) (u ∘ finCongr (by omega : k + l₀ + 2 + r₀ - 1 = k + l₀ + r₀ + 1)) +
        ((-1 : ℤˣ) ^ r₀) •
          compNR (k + l₀ + 1) (r₀ + 1)
            (((compNR (k + 2) (l₀ + 1) A B).domDomCongr
              (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))).curryLeft x) C
            (u ∘ finCongr (by omega : k + l₀ + 1 + (r₀ + 1) - 1 = k + l₀ + r₀ + 1)) := by
    change (compNR (k + l₀ + 2) (r₀ + 1)
          ((compNR (k + 2) (l₀ + 1) A B).domDomCongr
            (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))) C)
        (Matrix.vecCons x u ∘
          finCongr (by omega : k + l₀ + 2 + (r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1)) = _
    exact ha1
  have ha2' : ((compNR (k + 2) (l₀ + r₀ + 1) A
          ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
            (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))).domDomCongr
        (finCongr (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1))).curryLeft x u =
      compNR (k + 2) (l₀ + r₀) A
          ((compNR (l₀ + 1) r₀ B (C.curryLeft x)).domDomCongr
            (finCongr (by omega : l₀ + 1 + r₀ - 1 = l₀ + r₀)))
          (u ∘ finCongr (by omega : k + 2 + (l₀ + r₀) - 1 = k + l₀ + r₀ + 1)) +
        ((-1 : ℤˣ) ^ r₀) •
          compNR (k + 2) (l₀ + r₀) A
            ((compNR l₀ (r₀ + 1) (B.curryLeft x) C).domDomCongr
              (finCongr (by omega : l₀ + (r₀ + 1) - 1 = l₀ + r₀)))
            (u ∘ finCongr (by omega : k + 2 + (l₀ + r₀) - 1 = k + l₀ + r₀ + 1)) +
        ((-1 : ℤˣ) ^ (l₀ + r₀)) •
          compNR (k + 1) (l₀ + r₀ + 1) (A.curryLeft x)
            ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
              (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))
            (u ∘ finCongr (by omega : k + 1 + (l₀ + r₀ + 1) - 1 = k + l₀ + r₀ + 1)) := by
    have ha2'' : ((compNR (k + 2) (l₀ + r₀ + 1) A
            ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
              (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))).domDomCongr
          (finCongr
            (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1))).curryLeft x u =
        compNR (k + 2) (l₀ + r₀) A
            (((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
              (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1))).curryLeft x)
            (u ∘ finCongr (by omega : k + 2 + (l₀ + r₀) - 1 = k + l₀ + r₀ + 1)) +
          ((-1 : ℤˣ) ^ (l₀ + r₀)) •
            compNR (k + 1) (l₀ + r₀ + 1) (A.curryLeft x)
              ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
                (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1)))
              (u ∘ finCongr (by omega : k + 1 + (l₀ + r₀ + 1) - 1 = k + l₀ + r₀ + 1)) := by
      change (compNR (k + 2) (l₀ + r₀ + 1) A
            ((compNR (l₀ + 1) (r₀ + 1) B C).domDomCongr
              (finCongr (by omega : l₀ + 1 + (r₀ + 1) - 1 = l₀ + r₀ + 1))))
          (Matrix.vecCons x u ∘
            finCongr (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1)) = _
      have hvec := vecCons_comp_finCongr
        (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + l₀ + r₀ + 1) + 1)
        (by omega : k + (l₀ + r₀) + 1 = k + l₀ + r₀ + 1)
        (by omega : k + 2 + (l₀ + r₀ + 1) - 1 = (k + (l₀ + r₀) + 1) + 1) x u
      rw [hvec, ha2, comp_finCongr, comp_finCongr]
    rw [ha2'', hBC_cur, map_add, LinearMap.map_smul_of_tower, add_apply, smul_apply]
  have hAB_1 : compNR (k + l₀ + 1) (r₀ + 1)
        (((compNR (k + 2) (l₀ + 1) A B).domDomCongr
          (finCongr (by omega : k + 2 + (l₀ + 1) - 1 = k + l₀ + 2))).curryLeft x) C =
      compNR (k + l₀ + 1) (r₀ + 1)
          ((compNR (k + 2) l₀ A (B.curryLeft x)).domDomCongr
            (finCongr (by omega : k + 2 + l₀ - 1 = k + l₀ + 1))) C +
        ((-1 : ℤˣ) ^ l₀) • compNR (k + l₀ + 1) (r₀ + 1)
            ((compNR (k + 1) (l₀ + 1) (A.curryLeft x) B).domDomCongr
              (finCongr (by omega : k + 1 + (l₀ + 1) - 1 = k + l₀ + 1))) C := by
    rw [hAB_cur, map_add, LinearMap.map_smul_of_tower]; rfl
  rw [ha1', ha2', hAB_1, add_apply, smul_apply, smul_add, smul_sub, smul_sub, smul_smul,
    ← pow_add, add_comm r₀ l₀]
  abel

private lemma compNR_right_preLie_succ_step (m k l' r' : ℕ) (hm : l' + r' = m)
    (ih : ∀ m₁ < m, ∀ (k₀ l₀ r₀ : ℕ), l₀ + r₀ = m₁ →
      ∀ (K₀ : M [⋀^Fin (k₀ + 2)]→ₗ[R] M) (L₀ : M [⋀^Fin (l₀ + 1)]→ₗ[R] M)
        (P₀ : M [⋀^Fin (r₀ + 1)]→ₗ[R] M) (v₀ : Fin (k₀ + l₀ + r₀ + 2) → M),
      RightPreLieSucc k₀ l₀ r₀ K₀ L₀ P₀ v₀)
    (hk : ∀ (K' : M [⋀^Fin (k + 1)]→ₗ[R] M) (L' : M [⋀^Fin (l' + 1)]→ₗ[R] M)
        (P' : M [⋀^Fin (r' + 1)]→ₗ[R] M) (w' : Fin (k + l' + r' + 1) → M),
      compNR (k + l' + 1) (r' + 1)
            ((compNR (k + 1) (l' + 1) K' L').domDomCongr
              (finCongr (by omega : k + 1 + (l' + 1) - 1 = k + l' + 1))) P'
            (w' ∘ finCongr (by omega : (k + l' + 1) + (r' + 1) - 1 = k + l' + r' + 1)) -
          compNR (k + 1) (l' + r' + 1) K'
            ((compNR (l' + 1) (r' + 1) L' P').domDomCongr
              (finCongr (by omega : l' + 1 + (r' + 1) - 1 = l' + r' + 1)))
            (w' ∘ finCongr (by omega : k + 1 + (l' + r' + 1) - 1 = k + l' + r' + 1)) =
        ((-1 : ℤˣ) ^ (l' * r')) •
          (compNR (k + r' + 1) (l' + 1)
              ((compNR (k + 1) (r' + 1) K' P').domDomCongr
                (finCongr (by omega : k + 1 + (r' + 1) - 1 = k + r' + 1))) L'
              (w' ∘ finCongr (by omega : (k + r' + 1) + (l' + 1) - 1 = k + l' + r' + 1)) -
            compNR (k + 1) (r' + l' + 1) K'
              ((compNR (r' + 1) (l' + 1) P' L').domDomCongr
                (finCongr (by omega : r' + 1 + (l' + 1) - 1 = r' + l' + 1)))
              (w' ∘ finCongr (by omega : k + 1 + (r' + l' + 1) - 1 = k + l' + r' + 1))))
    (K : M [⋀^Fin (k + 2)]→ₗ[R] M) (L : M [⋀^Fin (l' + 1)]→ₗ[R] M)
    (P : M [⋀^Fin (r' + 1)]→ₗ[R] M) (v : Fin (k + l' + r' + 2) → M) :
    RightPreLieSucc k l' r' K L P v := by
  let lhsMap : M [⋀^Fin ((k + l' + r' + 1) + 1)]→ₗ[R] M :=
    (compNR (k + l' + 2) (r' + 1)
          ((compNR (k + 2) (l' + 1) K L).domDomCongr
            (finCongr (by omega : k + 2 + (l' + 1) - 1 = k + l' + 2))) P).domDomCongr
        (finCongr (by omega : k + l' + 2 + (r' + 1) - 1 = (k + l' + r' + 1) + 1)) -
      (compNR (k + 2) (l' + r' + 1) K
          ((compNR (l' + 1) (r' + 1) L P).domDomCongr
            (finCongr (by omega : l' + 1 + (r' + 1) - 1 = l' + r' + 1)))).domDomCongr
        (finCongr (by omega : k + 2 + (l' + r' + 1) - 1 = (k + l' + r' + 1) + 1))
  let rhsMap : M [⋀^Fin ((k + l' + r' + 1) + 1)]→ₗ[R] M :=
    ((-1 : ℤˣ) ^ (l' * r')) •
      ((compNR (k + r' + 2) (l' + 1)
            ((compNR (k + 2) (r' + 1) K P).domDomCongr
              (finCongr (by omega : k + 2 + (r' + 1) - 1 = k + r' + 2))) L).domDomCongr
          (finCongr (by omega : k + r' + 2 + (l' + 1) - 1 = (k + l' + r' + 1) + 1)) -
        (compNR (k + 2) (r' + l' + 1) K
            ((compNR (r' + 1) (l' + 1) P L).domDomCongr
              (finCongr (by omega : r' + 1 + (l' + 1) - 1 = r' + l' + 1)))).domDomCongr
          (finCongr (by omega : k + 2 + (r' + l' + 1) - 1 = (k + l' + r' + 1) + 1)))
  suffices hEq : lhsMap = rhsMap by
    exact congrArg (· (v ∘ finCongr (by omega : (k + l' + r' + 1) + 1 = k + l' + r' + 2))) hEq
  apply AlternatingMap.curryLeft_injective
  ext x w
  have t1 : (compNR (k + l' + 2) r'
          ((compNR (k + 2) (l' + 1) K L).domDomCongr
            (finCongr (by omega : k + 2 + (l' + 1) - 1 = k + l' + 2))) (P.curryLeft x)
          (w ∘ finCongr (by omega : k + l' + 2 + r' - 1 = k + l' + r' + 1)) -
        compNR (k + 2) (l' + r') K
          ((compNR (l' + 1) r' L (P.curryLeft x)).domDomCongr
            (finCongr (by omega : l' + 1 + r' - 1 = l' + r')))
          (w ∘ finCongr (by omega : k + 2 + (l' + r') - 1 = k + l' + r' + 1))) =
      ((-1 : ℤˣ) ^ (l' * r' + l')) •
        (compNR (k + r' + 1) (l' + 1)
            ((compNR (k + 2) r' K (P.curryLeft x)).domDomCongr
              (finCongr (by omega : k + 2 + r' - 1 = k + r' + 1))) L
            (w ∘ finCongr (by omega : k + r' + 1 + (l' + 1) - 1 = k + l' + r' + 1)) -
          compNR (k + 2) (r' + l') K
            ((compNR r' (l' + 1) (P.curryLeft x) L).domDomCongr
              (finCongr (by omega : r' + (l' + 1) - 1 = r' + l')))
            (w ∘ finCongr (by omega : k + 2 + (r' + l') - 1 = k + l' + r' + 1))) := by
    rcases r' with _ | r''
    · have h0 := compNR_right_preLie_zero_right K L (P.curryLeft x)
        (w ∘ finCongr (by omega : k + l' + 1 = k + l' + 1))
      rw [compNR_zero_left, domDomCongr_zero, compNR_of_zero_right, zero_apply, sub_zero,
        mul_zero, zero_add]
      simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at h0 ⊢
      exact h0
    · have hrec := ih (l' + r'') (by omega) k l' r'' rfl K L (P.curryLeft x)
        (w ∘ finCongr (by omega : k + l' + r'' + 2 = k + l' + (r'' + 1) + 1))
      have hpow : (-1 : ℤˣ) ^ (l' * r'') = (-1 : ℤˣ) ^ (l' * (r'' + 1) + l') := by
        rw [mul_add, mul_one, add_assoc, pow_add, show l' + l' = 2 * l' by omega,
          pow_mul (-1 : ℤˣ) 2 l', show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
      rw [← hpow]
      dsimp only [RightPreLieSucc] at hrec
      simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at hrec ⊢
      exact hrec
  have t2 : ((-1 : ℤˣ) ^ r') •
      (compNR (k + l' + 1) (r' + 1)
          ((compNR (k + 2) l' K (L.curryLeft x)).domDomCongr
            (finCongr (by omega : k + 2 + l' - 1 = k + l' + 1))) P
          (w ∘ finCongr (by omega : k + l' + 1 + (r' + 1) - 1 = k + l' + r' + 1)) -
        compNR (k + 2) (l' + r') K
          ((compNR l' (r' + 1) (L.curryLeft x) P).domDomCongr
            (finCongr (by omega : l' + (r' + 1) - 1 = l' + r')))
          (w ∘ finCongr (by omega : k + 2 + (l' + r') - 1 = k + l' + r' + 1))) =
      ((-1 : ℤˣ) ^ (l' * r')) •
        (compNR (k + r' + 2) l'
            ((compNR (k + 2) (r' + 1) K P).domDomCongr
              (finCongr (by omega : k + 2 + (r' + 1) - 1 = k + r' + 2))) (L.curryLeft x)
            (w ∘ finCongr (by omega : k + r' + 2 + l' - 1 = k + l' + r' + 1)) -
          compNR (k + 2) (r' + l') K
            ((compNR (r' + 1) l' P (L.curryLeft x)).domDomCongr
              (finCongr (by omega : r' + 1 + l' - 1 = r' + l')))
            (w ∘ finCongr (by omega : k + 2 + (r' + l') - 1 = k + l' + r' + 1))) := by
    rcases l' with _ | l''
    · have h0 := compNR_right_preLie_zero_right K P (L.curryLeft x)
        (w ∘ finCongr (by omega : k + r' + 1 = k + 0 + r' + 1))
      rw [compNR_zero_left, domDomCongr_zero, compNR_of_zero_right, zero_apply, sub_zero,
        zero_mul, pow_zero, one_smul]
      simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at h0 ⊢
      exact h0.symm
    · have hrec := ih (l'' + r') (by omega) k l'' r' rfl K (L.curryLeft x) P
        (w ∘ finCongr (by omega : k + l'' + r' + 2 = k + (l'' + 1) + r' + 1))
      have hpow : (-1 : ℤˣ) ^ r' * (-1 : ℤˣ) ^ (l'' * r') = (-1 : ℤˣ) ^ ((l'' + 1) * r') := by
        rw [← pow_add]; congr 1; ring
      have hrec' := congrArg (((-1 : ℤˣ) ^ r') • ·) hrec
      rw [smul_smul, hpow] at hrec'
      simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at hrec' ⊢
      exact hrec'
  have t3 : ((-1 : ℤˣ) ^ (l' + r')) •
      (compNR (k + l' + 1) (r' + 1)
          ((compNR (k + 1) (l' + 1) (K.curryLeft x) L).domDomCongr
            (finCongr (by omega : k + 1 + (l' + 1) - 1 = k + l' + 1))) P
          (w ∘ finCongr (by omega : k + l' + 1 + (r' + 1) - 1 = k + l' + r' + 1)) -
        compNR (k + 1) (l' + r' + 1) (K.curryLeft x)
          ((compNR (l' + 1) (r' + 1) L P).domDomCongr
            (finCongr (by omega : l' + 1 + (r' + 1) - 1 = l' + r' + 1)))
          (w ∘ finCongr (by omega : k + 1 + (l' + r' + 1) - 1 = k + l' + r' + 1))) =
      ((-1 : ℤˣ) ^ (l' * r' + r' + l')) •
        (compNR (k + r' + 1) (l' + 1)
            ((compNR (k + 1) (r' + 1) (K.curryLeft x) P).domDomCongr
              (finCongr (by omega : k + 1 + (r' + 1) - 1 = k + r' + 1))) L
            (w ∘ finCongr (by omega : k + r' + 1 + (l' + 1) - 1 = k + l' + r' + 1)) -
          compNR (k + 1) (r' + l' + 1) (K.curryLeft x)
            ((compNR (r' + 1) (l' + 1) P L).domDomCongr
              (finCongr (by omega : r' + 1 + (l' + 1) - 1 = r' + l' + 1)))
            (w ∘ finCongr (by omega : k + 1 + (r' + l' + 1) - 1 = k + l' + r' + 1))) := by
    have hrec := hk (K.curryLeft x) L P w
    have hrec' := congrArg (((-1 : ℤˣ) ^ (l' + r')) • ·) hrec
    rw [smul_smul, ← pow_add, show l' + r' + l' * r' = l' * r' + r' + l' by ring] at hrec'
    exact hrec'
  have hLHS := curryLeft_compNR_assoc_split K L P x w
  have hRHS := curryLeft_compNR_assoc_split K P L x
    (w ∘ finCongr (by omega : k + r' + l' + 1 = k + l' + r' + 1))
  simp only [comp_finCongr] at hRHS
  have hRcur : rhsMap.curryLeft x w =
      ((-1 : ℤˣ) ^ (l' * r')) •
        ((compNR (k + r' + 2) (l' + 1)
            ((compNR (k + 2) (r' + 1) K P).domDomCongr
              (finCongr (by omega : k + 2 + (r' + 1) - 1 = k + r' + 2))) L).domDomCongr
          (finCongr (by omega : k + r' + 2 + (l' + 1) - 1 = (k + r' + l' + 1) + 1)) -
        (compNR (k + 2) (r' + l' + 1) K
            ((compNR (r' + 1) (l' + 1) P L).domDomCongr
              (finCongr (by omega : r' + 1 + (l' + 1) - 1 = r' + l' + 1)))).domDomCongr
          (finCongr (by omega : k + 2 + (r' + l' + 1) - 1 = (k + r' + l' + 1) + 1))).curryLeft x
          (w ∘ finCongr (by omega : k + r' + l' + 1 = k + l' + r' + 1)) := by
    simp only [rhsMap, smul_apply, curryLeft_apply_apply, domDomCongr_apply, sub_apply]
    have hwvec1 := vecCons_comp_finCongr
      (by omega : k + r' + 2 + (l' + 1) - 1 = (k + l' + r' + 1) + 1)
      (by omega : k + r' + l' + 1 = k + l' + r' + 1)
      (by omega : k + r' + 2 + (l' + 1) - 1 = (k + r' + l' + 1) + 1) x w
    have hwvec2 := vecCons_comp_finCongr
      (by omega : k + 2 + (r' + l' + 1) - 1 = (k + l' + r' + 1) + 1)
      (by omega : k + r' + l' + 1 = k + l' + r' + 1)
      (by omega : k + 2 + (r' + l' + 1) - 1 = (k + r' + l' + 1) + 1) x w
    rw [hwvec1, hwvec2]
  dsimp only [lhsMap]
  rw [hLHS, hRcur, hRHS, t1, t2, t3, smul_add, smul_add, smul_smul, smul_smul,
    ← pow_add, ← pow_add, show l' * r' + (r' + l') = l' * r' + r' + l' by ring]
  abel

private lemma compNR_right_preLie_succ_left :
    ∀ (m k l' r' : ℕ), l' + r' = m →
    ∀ (K : M [⋀^Fin (k + 2)]→ₗ[R] M) (L : M [⋀^Fin (l' + 1)]→ₗ[R] M)
      (P : M [⋀^Fin (r' + 1)]→ₗ[R] M) (v : Fin (k + l' + r' + 2) → M),
    RightPreLieSucc k l' r' K L P v := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro k
  induction k with
  | zero =>
    intro l' r' hm K L P v
    refine compNR_right_preLie_succ_step m 0 l' r' hm ih (fun K' L' P' w' ↦ ?_) K L P v
    have hA := congrArg (fun g ↦ g (w' ∘ finCongr
        (by omega : (1 + (l' + 1) - 1) + (r' + 1) - 1 = 0 + l' + r' + 1)))
      (compNR_one_left_assoc (l' + 1) (r' + 1) (Or.inl (by omega)) K' L' P')
    have hB := congrArg (fun g ↦ g (w' ∘ finCongr
        (by omega : (1 + (r' + 1) - 1) + (l' + 1) - 1 = 0 + l' + r' + 1)))
      (compNR_one_left_assoc (r' + 1) (l' + 1) (Or.inl (by omega)) K' P' L')
    simp only [domDomCongr_apply, compNR_domDomCongr_eq, compNR_domDomCongr_right_eq,
      comp_finCongr] at hA hB ⊢
    change compNR (1 + (l' + 1) - 1) (r' + 1) (compNR 1 (l' + 1) K' L') P' _ -
        compNR 1 (l' + 1 + (r' + 1) - 1) K' (compNR (l' + 1) (r' + 1) L' P') _ =
      ((-1 : ℤˣ) ^ (l' * r')) •
        (compNR (1 + (r' + 1) - 1) (l' + 1) (compNR 1 (r' + 1) K' P') L' _ -
         compNR 1 (r' + 1 + (l' + 1) - 1) K' (compNR (r' + 1) (l' + 1) P' L') _)
    rw [← hA, ← hB, sub_self, sub_self, smul_zero]
  | succ k' ihk =>
    intro l' r' hm K L P v
    refine compNR_right_preLie_succ_step m (k' + 1) l' r' hm ih (fun K' L' P' w' ↦ ?_) K L P v
    have hrec := ihk l' r' hm K' L' P'
      (w' ∘ finCongr (by omega : k' + l' + r' + 2 = (k' + 1) + l' + r' + 1))
    dsimp only [RightPreLieSucc] at hrec
    simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at hrec ⊢
    exact hrec

/-- **Right pre-Lie identity for `compNR`** on homogeneous elements of arities `p + 1, q, r : ℕ`
with `1 ≤ q ∨ 1 ≤ r` (so all composition degrees agree in `ℕ`). -/
theorem compNR_right_preLie {p q r : ℕ} (hqr : 1 ≤ q ∨ 1 ≤ r)
    (K : M [⋀^Fin (p + 1)]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) (P : M [⋀^Fin r]→ₗ[R] M)
    (v : Fin ((p + 1) + q + r - 2) → M) :
    compNR ((p + 1) + q - 1) r (compNR (p + 1) q K L) P
          (v ∘ finCongr (by omega : (p + 1 + q - 1) + r - 1 = (p + 1) + q + r - 2)) -
        compNR (p + 1) (q + r - 1) K (compNR q r L P)
          (v ∘ finCongr (by omega : p + 1 + (q + r - 1) - 1 = (p + 1) + q + r - 2)) =
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        (compNR ((p + 1) + r - 1) q (compNR (p + 1) r K P) L
            (v ∘ finCongr (by omega : (p + 1 + r - 1) + q - 1 = (p + 1) + q + r - 2)) -
          compNR (p + 1) (r + q - 1) K (compNR r q P L)
            (v ∘ finCongr (by omega : p + 1 + (r + q - 1) - 1 = (p + 1) + q + r - 2))) := by
  rcases p with _ | k
  · have hL := congrArg (fun g ↦ g (v ∘ finCongr (by omega : (1 + q - 1) + r - 1 = 1 + q + r - 2)))
      (compNR_one_left_assoc q r hqr K L P)
    have hR := congrArg (fun g ↦ g (v ∘ finCongr (by omega : (1 + r - 1) + q - 1 = 1 + q + r - 2)))
      (compNR_one_left_assoc r q hqr.symm K P L)
    simp only [domDomCongr_apply] at hL hR
    rw [show compNR (0 + 1 + q - 1) r (compNR (0 + 1) q K L) P
        (v ∘ finCongr (by omega : (0 + 1 + q - 1) + r - 1 = (0 + 1) + q + r - 2)) =
      compNR (0 + 1) (q + r - 1) K (compNR q r L P)
        (v ∘ finCongr (by omega : 0 + 1 + (q + r - 1) - 1 = (0 + 1) + q + r - 2)) from hL.symm,
      show compNR (0 + 1 + r - 1) q (compNR (0 + 1) r K P) L
        (v ∘ finCongr (by omega : (0 + 1 + r - 1) + q - 1 = (0 + 1) + q + r - 2)) =
      compNR (0 + 1) (r + q - 1) K (compNR r q P L)
        (v ∘ finCongr (by omega : 0 + 1 + (r + q - 1) - 1 = (0 + 1) + q + r - 2)) from hR.symm,
      sub_self, sub_self, smul_zero]
  · rcases q with _ | l' <;> rcases r with _ | r'
    · exact absurd hqr (by simp)
    · have h0 := compNR_right_preLie_zero_right K P L
        (v ∘ finCongr (by omega : k + r' + 1 = k + 1 + 1 + 0 + (r' + 1) - 2))
      have hs : (((0 : ℕ) : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1) = -(r' : ℤ) := by push_cast; ring
      have hsPow : ((((0 : ℕ) : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow =
          (-1 : ℤˣ) ^ r' := by rw [hs, Int.negOnePow_neg, negOnePow_natCast]
      rw [hsPow, compNR_zero_left, compNR_of_zero_right, zero_apply, sub_zero]
      have h0' := congrArg (((-1 : ℤˣ) ^ r') • ·) h0
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide,
        one_pow, one_smul] at h0'
      simp only [compNR_domDomCongr_eq, comp_finCongr] at h0'
      exact h0'.symm
    · have h0 := compNR_right_preLie_zero_right K L P
        (v ∘ finCongr (by omega : k + l' + 1 = k + 1 + 1 + (l' + 1) + 0 - 2))
      have hs : ((((l' + 1 : ℕ) : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1)) = -(l' : ℤ) := by push_cast; ring
      have hsPow : ((((l' + 1 : ℕ) : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1)).negOnePow =
          (-1 : ℤˣ) ^ l' := by rw [hs, Int.negOnePow_neg, negOnePow_natCast]
      rw [hsPow, compNR_zero_left, compNR_of_zero_right, zero_apply, sub_zero]
      simp only [compNR_domDomCongr_eq, comp_finCongr] at h0
      exact h0
    · have hs : ((((l' + 1 : ℕ) : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow =
          (-1 : ℤˣ) ^ (l' * r') := by
        have : (((l' + 1 : ℕ) : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1) = (l' * r' : ℕ) := by
          push_cast; ring
        rw [this, negOnePow_natCast]
      rw [hs]
      have hsub := compNR_right_preLie_succ_left (l' + r') k l' r' rfl K L P
        (v ∘ finCongr (by omega : k + l' + r' + 2 = k + 1 + 1 + (l' + 1) + (r' + 1) - 2))
      dsimp only [RightPreLieSucc] at hsub
      simp only [compNR_domDomCongr_eq, compNR_domDomCongr_right_eq, comp_finCongr] at hsub
      exact hsub

end CompNR

section BracketNR

open scoped DirectSum

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- The graded `R`-module of all finite-arity alternating endomorphisms on `M`, indexed by `ℕ`. -/
abbrev AlternatingCochain : Type _ :=
  ⨁ n : ℕ, (M [⋀^Fin n]→ₗ[R] M)

/-- The `ℤ`-grading on `AlternatingCochain R M`, sending arity `n : ℕ` to degree `(n : ℤ)` and
negative degrees to `⊥`. -/
def alternatingCochainPiece : ℤ → Submodule R (AlternatingCochain R M)
  | Int.ofNat n => LinearMap.range (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) n)
  | Int.negSucc _ => ⊥

@[simp]
theorem alternatingCochainPiece_ofNat (n : ℕ) :
    alternatingCochainPiece R M (n : ℤ) =
      LinearMap.range (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) n) := rfl

@[simp]
theorem alternatingCochainPiece_negSucc (n : ℕ) :
    alternatingCochainPiece R M (Int.negSucc n) = ⊥ := rfl

theorem lof_mem_alternatingCochainPiece (n : ℕ) (K : M [⋀^Fin n]→ₗ[R] M) :
    DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) n K ∈ alternatingCochainPiece R M (n : ℤ) :=
  ⟨K, rfl⟩

private lemma lof_zero_eq_zero (k : ℕ) :
    DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) k (0 : M [⋀^Fin k]→ₗ[R] M) = 0 :=
  (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) k).map_zero

/-- Canonical inclusion of `n`-ary alternating maps into the degree-`n` piece. -/
noncomputable def lofPieceInclusion (n : ℕ) :
    (M [⋀^Fin n]→ₗ[R] M) →ₗ[R] alternatingCochainPiece R M (n : ℤ) where
  toFun K := ⟨DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) n K, ⟨K, rfl⟩⟩
  map_add' K₁ K₂ := by ext1; simp only [Submodule.coe_add, map_add]
  map_smul' c K := by ext1; simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

/-- Homogeneous decomposition map sending `AlternatingCochain R M` into `ℤ`-graded pieces. -/
noncomputable def decomposeCochain :
    AlternatingCochain R M →ₗ[R] ⨁ d : ℤ, alternatingCochainPiece R M d :=
  DirectSum.toModule R ℕ (⨁ d : ℤ, alternatingCochainPiece R M d) fun n ↦
    (DirectSum.lof R ℤ (fun d ↦ alternatingCochainPiece R M d) (n : ℤ)).comp
      (lofPieceInclusion R M n)

/-- `ℤ`-graded direct-sum decomposition instance for `alternatingCochainPiece R M`. -/
noncomputable instance instDecompositionAlternatingCochain :
    DirectSum.Decomposition (alternatingCochainPiece R M) where
  decompose' := decomposeCochain R M
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | @of n K =>
      rw [← DirectSum.lof_eq_of R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) n K, decomposeCochain,
        DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
      rfl
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
  right_inv d := by
    refine DirectSum.induction_on (motive := fun d ↦
        decomposeCochain R M (DirectSum.coeAddMonoidHom (alternatingCochainPiece R M) d) = d)
      d (by simp) (fun p ⟨y, hy⟩ ↦ ?_) (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    rw [DirectSum.coeAddMonoidHom_of]
    rcases p with n | m
    · obtain ⟨K, rfl⟩ := hy
      rw [decomposeCochain, DirectSum.toModule_lof, LinearMap.comp_apply]
      rfl
    · have hy0 : y = 0 := hy
      subst hy0
      have hzero : (⟨0, hy⟩ : alternatingCochainPiece R M (Int.negSucc m)) = 0 := rfl
      rw [hzero, AddMonoidHom.map_zero, Submodule.coe_zero, LinearMap.map_zero]

/-- Degree-`p` component of the bilinear circle composition `compNRDS`. -/
noncomputable def compNRDSAt (p : ℕ) :
    (M [⋀^Fin p]→ₗ[R] M) →ₗ[R] AlternatingCochain R M →ₗ[R] AlternatingCochain R M where
  toFun K :=
    DirectSum.toModule R ℕ (AlternatingCochain R M) fun q ↦
      (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p + q - 1)).comp (compNR p q K)
  map_add' K₁ K₂ := by
    apply DirectSum.linearMap_ext
    intro q; ext L
    simp only [LinearMap.add_apply, DirectSum.toModule_lof, LinearMap.comp_apply, map_add]
  map_smul' c K := by
    apply DirectSum.linearMap_ext
    intro q; ext L
    simp only [RingHom.id_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
      LinearMap.comp_apply, map_smul]

/-- Bilinear Nijenhuis–Richardson circle composition on `AlternatingCochain R M`. -/
noncomputable def compNRDS :
    AlternatingCochain R M →ₗ[R] AlternatingCochain R M →ₗ[R] AlternatingCochain R M :=
  DirectSum.toModule R ℕ (AlternatingCochain R M →ₗ[R] AlternatingCochain R M) (compNRDSAt R M)

@[simp]
theorem compNRDS_lof_lof (p q : ℕ) (K : M [⋀^Fin p]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) :
    compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L) =
      DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p + q - 1) (compNR p q K L) := by
  rw [compNRDS, DirectSum.toModule_lof, compNRDSAt]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.comp_apply]

private lemma lof_domDomCongr {p p' : ℕ} (h : p = p') (f : M [⋀^Fin p]→ₗ[R] M) :
    DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p' (f.domDomCongr (finCongr h)) =
      DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p f := by
  subst h; simp

/-- Homogeneous right pre-Lie identity on `compNRDS` for all `p, q, r : ℕ`. -/
theorem compNRDS_right_preLie_lof (p q r : ℕ) (K : M [⋀^Fin p]→ₗ[R] M)
    (L : M [⋀^Fin q]→ₗ[R] M) (P : M [⋀^Fin r]→ₗ[R] M) :
    compNRDS R M (compNRDS R M
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L))
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P) -
      compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L)
          (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P)) =
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        (compNRDS R M (compNRDS R M
            (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
            (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P))
            (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L) -
          compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
            (compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P)
              (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L))) := by
  simp only [compNRDS_lof_lof]
  by_cases hqr : 1 ≤ q ∨ 1 ≤ r
  · rcases p with _ | p'
    · simp only [compNR_zero_left, lof_zero_eq_zero, LinearMap.map_zero₂, sub_self, smul_zero]
    · have h1 : DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) ((p' + 1 + q - 1) + r - 1)
          (compNR (p' + 1 + q - 1) r (compNR (p' + 1) q K L) P) =
          DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + q + r - 2)
            ((compNR (p' + 1 + q - 1) r (compNR (p' + 1) q K L) P).domDomCongr
              (finCongr (by omega))) := (lof_domDomCongr R M (by omega) _).symm
      have h2 : DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + (q + r - 1) - 1)
          (compNR (p' + 1) (q + r - 1) K (compNR q r L P)) =
          DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + q + r - 2)
            ((compNR (p' + 1) (q + r - 1) K (compNR q r L P)).domDomCongr
              (finCongr (by omega))) := (lof_domDomCongr R M (by omega) _).symm
      have h3 : DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) ((p' + 1 + r - 1) + q - 1)
          (compNR (p' + 1 + r - 1) q (compNR (p' + 1) r K P) L) =
          DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + q + r - 2)
            ((compNR (p' + 1 + r - 1) q (compNR (p' + 1) r K P) L).domDomCongr
              (finCongr (by omega))) := (lof_domDomCongr R M (by omega) _).symm
      have h4 : DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + (r + q - 1) - 1)
          (compNR (p' + 1) (r + q - 1) K (compNR r q P L)) =
          DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + q + r - 2)
            ((compNR (p' + 1) (r + q - 1) K (compNR r q P L)).domDomCongr
              (finCongr (by omega))) := (lof_domDomCongr R M (by omega) _).symm
      rw [h1, h2, h3, h4, ← map_sub, ← map_sub, Units.smul_def,
        ← map_zsmul (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p' + 1 + q + r - 2))]
      congr 1; ext v; simp only [sub_apply, smul_apply, domDomCongr_apply]
      simpa [Units.smul_def] using compNR_right_preLie hqr K L P v
  · push Not at hqr
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq0 hr0
    rcases p with _ | _ | k
    · rw [show compNR (0 + 0 - 1) 0 (compNR 0 0 K L) P = 0 from rfl,
        show compNR 0 (0 + 0 - 1) K (compNR 0 0 L P) = 0 from rfl,
        show compNR (0 + 0 - 1) 0 (compNR 0 0 K P) L = 0 from rfl,
        show compNR 0 (0 + 0 - 1) K (compNR 0 0 P L) = 0 from rfl,
        lof_zero_eq_zero, sub_self, smul_zero]
    · rw [show compNR (0 + 1 + 0 - 1) 0 (compNR (0 + 1) 0 K L) P = 0 from rfl,
        show compNR (0 + 1) (0 + 0 - 1) K (compNR 0 0 L P) = 0 from compNR_of_zero_right K,
        show compNR (0 + 1 + 0 - 1) 0 (compNR (0 + 1) 0 K P) L = 0 from rfl,
        show compNR (0 + 1) (0 + 0 - 1) K (compNR 0 0 P L) = 0 from compNR_of_zero_right K,
        lof_zero_eq_zero, sub_self, smul_zero]
    · rw [show compNR 0 0 L P = 0 from rfl, show compNR 0 0 P L = 0 from rfl,
        compNR_of_zero_right, lof_zero_eq_zero, sub_zero, sub_zero,
        show (((0 : ℕ) : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1) = (1 : ℤ) from rfl,
        Int.negOnePow_one, Units.neg_smul, one_smul, ← map_neg]
      simp only [Nat.add_zero]
      congr 1; ext v
      change compNR (k + 1) 0 (compNR (k + 2) 0 K L) P v =
        (-compNR (k + 1) 0 (compNR (k + 2) 0 K P) L) v
      have h1 := curryLeft_compNR_zero_right (compNR (k + 2) 0 K L) P
      have h2 := curryLeft_compNR_zero_right (compNR (k + 2) 0 K P) L
      have hKL := curryLeft_compNR_zero_right K L
      have hKP := curryLeft_compNR_zero_right K P
      have hsw := congrArg (fun g ↦ g (v ∘ finCongr (by omega : k = (k + 2) + 0 - 1 + 0 - 1)))
        (curryLeft_curryLeft_eq_neg K (L ![]) (P ![]))
      simp only [_root_.neg_apply] at hsw
      have hv1 : compNR (k + 1) 0 (compNR (k + 2) 0 K L) P v =
          (K.curryLeft (L ![])).curryLeft (P ![]) (v ∘ finCongr (by omega)) := by
        rw [h1, domDomCongr_apply, hKL, curryLeft_domDomCongr']
        rfl
      have hv2 : compNR (k + 1) 0 (compNR (k + 2) 0 K P) L v =
          (K.curryLeft (P ![])).curryLeft (L ![]) (v ∘ finCongr (by omega)) := by
        rw [h2, domDomCongr_apply, hKP, curryLeft_domDomCongr']
        rfl
      rw [hv1, _root_.neg_apply, hv2]
      exact hsw

/-- General right pre-Lie identity on `compNRDS` for arbitrary homogeneous cochains `x, y, z`. -/
theorem compNRDS_right_preLie {p q r : ℤ} {x y z : AlternatingCochain R M}
    (hx : x ∈ alternatingCochainPiece R M p) (hy : y ∈ alternatingCochainPiece R M q)
    (hz : z ∈ alternatingCochainPiece R M r) :
    compNRDS R M (compNRDS R M x y) z - compNRDS R M x (compNRDS R M y z) =
      ((q - 1) * (r - 1)).negOnePow •
        (compNRDS R M (compNRDS R M x z) y - compNRDS R M x (compNRDS R M z y)) := by
  rcases p with p | m
  · obtain ⟨K, rfl⟩ := hx
    rcases q with q | n
    · obtain ⟨L, rfl⟩ := hy
      rcases r with r | o
      · obtain ⟨P, rfl⟩ := hz
        simpa using compNRDS_right_preLie_lof R M p q r K L P
      · have hz0 : z = 0 := hz; subst hz0; simp
    · have hy0 : y = 0 := hy; subst hy0; simp
  · have hx0 : x = 0 := hx; subst hx0; simp

/-- Degree-`p` component of the Nijenhuis–Richardson graded Lie bracket `bracketNR`. -/
noncomputable def bracketNRAt (p : ℕ) :
    (M [⋀^Fin p]→ₗ[R] M) →ₗ[R] AlternatingCochain R M →ₗ[R] AlternatingCochain R M where
  toFun K :=
    DirectSum.toModule R ℕ (AlternatingCochain R M) fun q ↦
      (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (p + q - 1)).comp (compNR p q K) -
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (q + p - 1)).comp
            (LinearMap.flip (compNR q p) K)
  map_add' K₁ K₂ := by
    apply DirectSum.linearMap_ext
    intro q; ext L
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, map_add, DirectSum.toModule_lof, LinearMap.add_apply, smul_add]
    abel_nf
  map_smul' c K := by
    apply DirectSum.linearMap_ext
    intro q; ext L
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, map_smul, DirectSum.toModule_lof, RingHom.id_apply, smul_sub,
      smul_comm c]

/-- The **Nijenhuis–Richardson graded Lie bracket** on `AlternatingCochain R M` of degree
`s = -1`: on homogeneous elements `(K, L)` of arities `(p, q)`,
`[K, L]_{NR} = K ∘_{NR} L - (-1)^((p - 1) * (q - 1)) • L ∘_{NR} K`. -/
noncomputable def bracketNR :
    AlternatingCochain R M →ₗ[R] AlternatingCochain R M →ₗ[R] AlternatingCochain R M :=
  DirectSum.toModule R ℕ (AlternatingCochain R M →ₗ[R] AlternatingCochain R M) (bracketNRAt R M)

@[simp]
theorem bracketNR_lof_lof (p q : ℕ) (K : M [⋀^Fin p]→ₗ[R] M) (L : M [⋀^Fin q]→ₗ[R] M) :
    bracketNR R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L) =
      compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
          (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L) -
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) q L)
            (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K) := by
  rw [bracketNR, DirectSum.toModule_lof, bracketNRAt]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, compNRDS_lof_lof]

private lemma bracketNR_lof_zero_zero (K L : M [⋀^Fin 0]→ₗ[R] M) :
    bracketNR R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 L) = 0 := by
  rw [bracketNR_lof_lof R M, compNRDS_lof_lof, compNRDS_lof_lof, compNR_zero_left,
    compNR_zero_left, lof_zero_eq_zero, smul_zero, sub_self]

private lemma bracketNR_lof_zero_left (r : ℕ) (K : M [⋀^Fin 0]→ₗ[R] M)
    (P : M [⋀^Fin r]→ₗ[R] M) :
    bracketNR R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P) =
      -(((0 : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) r P)
          (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 K) := by
  rw [bracketNR_lof_lof R M, compNRDS_lof_lof, compNR_zero_left, lof_zero_eq_zero, zero_sub,
    Nat.cast_zero, ← Units.neg_smul]

private lemma bracketNR_lof_zero_right (p : ℕ) (K : M [⋀^Fin p]→ₗ[R] M)
    (L : M [⋀^Fin 0]→ₗ[R] M) :
    bracketNR R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 L) =
      compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) p K)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 L) := by
  rw [bracketNR_lof_lof R M, compNRDS_lof_lof, compNRDS_lof_lof, compNR_zero_left,
    lof_zero_eq_zero, smul_zero, sub_zero]

private lemma compNRDS_lof_zero_left (W : M [⋀^Fin 0]→ₗ[R] M) (s : ℕ)
    (U : M [⋀^Fin s]→ₗ[R] M) :
    compNRDS R M (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) 0 W)
        (DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) s U) = 0 := by
  rw [compNRDS_lof_lof, compNR_zero_left, lof_zero_eq_zero]

/-- **Nijenhuis–Richardson Theorem**: `(AlternatingCochain R M, alternatingCochainPiece R M)` with
`bracketNR R M` is a graded Lie algebra of degree `-1` over any commutative ring `R`. -/
theorem isGradedLieAlgebra_bracketNR :
    TauCeti.IsGradedLieAlgebra (alternatingCochainPiece R M) (-1) (bracketNR R M) where
  bracket_mem {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L, rfl⟩ := hy
        rw [bracketNR_lof_lof, compNRDS_lof_lof, compNRDS_lof_lof]
        rcases p with _ | p' <;> rcases q with _ | q'
        · rw [compNR_zero_left, compNR_zero_left, lof_zero_eq_zero, smul_zero, sub_self]
          exact zero_mem (alternatingCochainPiece R M _)
        · simp only [compNR_zero_left, lof_zero_eq_zero, zero_sub]
          have hdeg : Int.ofNat 0 + Int.ofNat (q' + 1) + (-1 : ℤ) =
              ((q' + 1 + 0 - 1 : ℕ) : ℤ) := by
            change (0 : ℤ) + ((q' + 1 : ℕ) : ℤ) + (-1 : ℤ) = _; omega
          rw [hdeg, Units.smul_def]
          exact neg_mem (zsmul_mem (lof_mem_alternatingCochainPiece R M _ _) _)
        · simp only [compNR_zero_left, lof_zero_eq_zero, smul_zero, sub_zero]
          have hdeg : Int.ofNat (p' + 1) + Int.ofNat 0 + (-1 : ℤ) =
              ((p' + 1 + 0 - 1 : ℕ) : ℤ) := by
            change ((p' + 1 : ℕ) : ℤ) + (0 : ℤ) + (-1 : ℤ) = _; omega
          rw [hdeg]
          exact lof_mem_alternatingCochainPiece R M _ _
        · have hdeg1 : Int.ofNat (p' + 1) + Int.ofNat (q' + 1) + (-1 : ℤ) =
              ((p' + 1 + (q' + 1) - 1 : ℕ) : ℤ) := by
            change ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) + (-1 : ℤ) = _; omega
          have hdeg2 : p' + 1 + (q' + 1) - 1 = q' + 1 + (p' + 1) - 1 := by omega
          rw [hdeg1, Units.smul_def]
          have hmem : DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M)
              (q' + 1 + (p' + 1) - 1) (compNR (q' + 1) (p' + 1) L K) ∈
              alternatingCochainPiece R M ((p' + 1 + (q' + 1) - 1 : ℕ) : ℤ) := by
            rw [hdeg2]; exact lof_mem_alternatingCochainPiece R M _ _
          exact sub_mem (lof_mem_alternatingCochainPiece R M _ _) (zsmul_mem hmem _)
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  skew {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L, rfl⟩ := hy
        rw [bracketNR_lof_lof, bracketNR_lof_lof, smul_sub, smul_smul,
          show (Int.ofNat p + (-1 : ℤ)) * (Int.ofNat q + (-1 : ℤ)) =
              ((p : ℤ) - 1) * ((q : ℤ) - 1) by
            change ((p : ℤ) + (-1 : ℤ)) * ((q : ℤ) + (-1 : ℤ)) = _; ring,
          show ((q : ℤ) - 1) * ((p : ℤ) - 1) = ((p : ℤ) - 1) * ((q : ℤ) - 1) by ring,
          ← Int.negOnePow_add,
          show ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((p : ℤ) - 1) * ((q : ℤ) - 1) =
            2 * (((p : ℤ) - 1) * ((q : ℤ) - 1)) by ring,
          Int.negOnePow_two_mul, one_smul, neg_sub]
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  jacobi {p q r x y z} hx hy hz := by
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L, rfl⟩ := hy
        rcases r with r | o
        · obtain ⟨P, rfl⟩ := hz
          let a : ℤ := (p : ℤ) - 1
          let b : ℤ := (q : ℤ) - 1
          let c : ℤ := (r : ℤ) - 1
          have hExp (u v : ℕ) (huv : 1 ≤ u ∨ 1 ≤ v) :
              (((u + v - 1 : ℕ) : ℤ) - 1) = ((u : ℤ) - 1) + ((v : ℤ) - 1) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ u + v)]; omega
          by_cases h00 : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 0)
          · have hp2_clean (n : ℕ) (X : M [⋀^Fin (n + 1)]→ₗ[R] M)
                (U V : M [⋀^Fin 0]→ₗ[R] M) :
                DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (n + 1 + 0 - 1 + 0 - 1)
                    (compNR (n + 1 + 0 - 1) 0 (compNR (n + 1) 0 X U) V) =
                  (-1 : ℤˣ) • DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M)
                      (n + 1 + 0 - 1 + 0 - 1)
                    (compNR (n + 1 + 0 - 1) 0 (compNR (n + 1) 0 X V) U) := by
              have hp := compNRDS_right_preLie_lof R M (n + 1) 0 0 X U V
              simp only [compNRDS_lof_lof] at hp
              have hz (A B : M [⋀^Fin 0]→ₗ[R] M) :
                  DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (n + 1 + (0 + 0 - 1) - 1)
                    (compNR (n + 1) (0 + 0 - 1) X (compNR 0 0 A B)) = 0 := by
                change DirectSum.lof R ℕ (fun i ↦ M [⋀^Fin i]→ₗ[R] M) (n + 1 + 0 - 1)
                    (compNR (n + 1) 0 X 0) = 0
                rw [compNR_of_zero_right, lof_zero_eq_zero]
              rw [hz U V, hz V U, sub_zero, sub_zero,
                show (((0 : ℕ) : ℤ) - 1) * (((0 : ℕ) : ℤ) - 1) = (1 : ℤ) from rfl,
                Int.negOnePow_one] at hp
              exact hp
            rcases h00 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases r with _ | r'
              · simp [bracketNR_lof_zero_zero R M]
              · have hp2 := hp2_clean r' P L K
                rw [bracketNR_lof_zero_left R M (r' + 1) L P, bracketNR_lof_zero_zero R M K L,
                  bracketNR_lof_zero_left R M (r' + 1) K P, compNRDS_lof_lof, compNRDS_lof_lof,
                  Units.neg_smul, Units.neg_smul, map_neg, LinearMap.map_smul_of_tower,
                  LinearMap.map_zero, LinearMap.zero_apply, map_neg, LinearMap.map_smul_of_tower,
                  bracketNR_lof_zero_left R M _ K _, bracketNR_lof_zero_left R M _ L _,
                  compNRDS_lof_lof, compNRDS_lof_lof, zero_add]
                simp only [Units.neg_smul, smul_neg, neg_neg, smul_smul]
                have hexp1 : (((0 : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1)).negOnePow *
                    (((0 : ℤ) - 1) * (((r' + 1 + 0 - 1 : ℕ) : ℤ) - 1)).negOnePow = (-1 : ℤˣ) := by
                  have hnum : (((0 : ℤ) - 1) * (((r' + 1 : ℕ) : ℤ) - 1)) +
                      (((0 : ℤ) - 1) * (((r' + 1 + 0 - 1 : ℕ) : ℤ) - 1)) =
                      -(2 * (r' : ℤ)) + 1 := by
                    push_cast [Nat.cast_sub (by omega : 1 ≤ r' + 1)]; ring
                  rw [← Int.negOnePow_add, hnum, Int.negOnePow_add, Int.negOnePow_neg,
                    Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
                have hexp2 : (Int.ofNat 0 + -1) * (Int.ofNat 0 + -1) = (1 : ℤ) := by
                  change ((0 : ℤ) + -1) * ((0 : ℤ) + -1) = 1; ring
                rw [hexp1, hexp2, Int.negOnePow_one, hp2, smul_smul,
                  show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from by decide, one_smul]
            · rcases q with _ | q'
              · simp [bracketNR_lof_zero_zero R M]
              · have hp2 := hp2_clean q' L K P
                rw [bracketNR_lof_zero_right R M (q' + 1) L P,
                  bracketNR_lof_zero_left R M (q' + 1) K L, bracketNR_lof_zero_zero R M K P,
                  compNRDS_lof_lof, compNRDS_lof_lof, bracketNR_lof_zero_left R M _ K _,
                  compNRDS_lof_lof, Units.neg_smul, Units.neg_smul, LinearMap.map_neg,
                  LinearMap.map_smul_of_tower, LinearMap.map_zero, LinearMap.neg_apply,
                  LinearMap.smul_apply, smul_zero,
                  show ∀ (u : AlternatingCochain R M), u + 0 = u from add_zero,
                  bracketNR_lof_zero_right R M (q' + 1 + 0 - 1) (compNR (q' + 1) 0 L K) P,
                  compNRDS_lof_lof]
                have hexp : (((0 : ℤ) - 1) * (((q' + 1 : ℕ) : ℤ) - 1)).negOnePow =
                    -(((0 : ℤ) - 1) * (((q' + 1 + 0 - 1 : ℕ) : ℤ) - 1)).negOnePow := by
                  have : ((0 : ℤ) - 1) * (((q' + 1 : ℕ) : ℤ) - 1) =
                      ((0 : ℤ) - 1) * (((q' + 1 + 0 - 1 : ℕ) : ℤ) - 1) + (-1 : ℤ) := by
                    push_cast [Nat.cast_sub (by omega : 1 ≤ q' + 1)]; ring
                  rw [this, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg,
                    mul_one]
                rw [hexp, hp2, Units.neg_smul, neg_neg, smul_smul, mul_neg, mul_one,
                  Units.neg_smul]
            · rcases p with _ | p'
              · simp [bracketNR_lof_zero_zero R M]
              · have hp2 := hp2_clean p' K L P
                rw [bracketNR_lof_zero_zero R M L P, LinearMap.map_zero,
                  bracketNR_lof_zero_right R M (p' + 1) K L,
                  bracketNR_lof_zero_right R M (p' + 1) K P, compNRDS_lof_lof, compNRDS_lof_lof,
                  bracketNR_lof_zero_right R M _ _ P, compNRDS_lof_lof,
                  bracketNR_lof_zero_left R M _ L _, compNRDS_lof_lof, Units.neg_smul, smul_neg,
                  smul_smul]
                have hexp : ((Int.ofNat (p' + 1) + -1) * (Int.ofNat 0 + -1) +
                    ((0 : ℤ) - 1) * (((p' + 1 + 0 - 1 : ℕ) : ℤ) - 1)) =
                    -(2 * (p' : ℤ)) + 1 := by
                  change (((p' + 1 : ℕ) : ℤ) + -1) * (-1 : ℤ) + _ = _
                  push_cast [Nat.cast_sub (by omega : 1 ≤ p' + 1)]; ring
                rw [← Int.negOnePow_add, hexp, Int.negOnePow_add, Int.negOnePow_neg,
                  Int.negOnePow_two_mul, Int.negOnePow_one, one_mul, Units.neg_smul, one_smul,
                  neg_neg, hp2, Units.neg_smul, one_smul, neg_add_cancel]
          · push Not at h00
            have hqr : 1 ≤ q ∨ 1 ≤ r := by omega
            have hpq : 1 ≤ p ∨ 1 ≤ q := by omega
            have hpr : 1 ≤ p ∨ 1 ≤ r := by omega
            have h1 := compNRDS_right_preLie_lof R M p q r K L P
            have h2 := compNRDS_right_preLie_lof R M q p r L K P
            have h3 := compNRDS_right_preLie_lof R M r q p P L K
            rw [bracketNR_lof_lof R M q r L P, bracketNR_lof_lof R M p q K L,
              bracketNR_lof_lof R M p r K P, compNRDS_lof_lof, compNRDS_lof_lof,
              compNRDS_lof_lof, compNRDS_lof_lof, compNRDS_lof_lof, compNRDS_lof_lof]
            simp only [map_sub, LinearMap.map_smul_of_tower, LinearMap.sub_apply,
              LinearMap.smul_apply]
            rw [bracketNR_lof_lof R M, bracketNR_lof_lof R M, bracketNR_lof_lof R M,
              bracketNR_lof_lof R M, bracketNR_lof_lof R M, bracketNR_lof_lof R M,
              hExp q r hqr, hExp p q hpq, hExp p r hpr,
              hExp r q hqr.symm, hExp q p hpq.symm, hExp r p hpr.symm]
            simp only [← compNRDS_lof_lof]
            have h1' : compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ p K)
                  (DirectSum.lof R ℕ _ q L)) (DirectSum.lof R ℕ _ r P) =
                compNRDS R M (DirectSum.lof R ℕ _ p K) (compNRDS R M (DirectSum.lof R ℕ _ q L)
                  (DirectSum.lof R ℕ _ r P)) +
                  (b * c).negOnePow • (compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ p K)
                      (DirectSum.lof R ℕ _ r P)) (DirectSum.lof R ℕ _ q L) -
                    compNRDS R M (DirectSum.lof R ℕ _ p K) (compNRDS R M (DirectSum.lof R ℕ _ r P)
                      (DirectSum.lof R ℕ _ q L))) := by
              dsimp only [b, c]
              rw [eq_add_of_sub_eq h1, add_comm]
            have h2' : compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ q L)
                  (DirectSum.lof R ℕ _ p K)) (DirectSum.lof R ℕ _ r P) =
                compNRDS R M (DirectSum.lof R ℕ _ q L) (compNRDS R M (DirectSum.lof R ℕ _ p K)
                  (DirectSum.lof R ℕ _ r P)) +
                  (a * c).negOnePow • (compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ q L)
                      (DirectSum.lof R ℕ _ r P)) (DirectSum.lof R ℕ _ p K) -
                    compNRDS R M (DirectSum.lof R ℕ _ q L) (compNRDS R M (DirectSum.lof R ℕ _ r P)
                      (DirectSum.lof R ℕ _ p K))) := by
              dsimp only [a, c]
              rw [eq_add_of_sub_eq h2, add_comm]
            have h3' : compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ r P)
                  (DirectSum.lof R ℕ _ q L)) (DirectSum.lof R ℕ _ p K) =
                compNRDS R M (DirectSum.lof R ℕ _ r P) (compNRDS R M (DirectSum.lof R ℕ _ q L)
                  (DirectSum.lof R ℕ _ p K)) +
                  (a * b).negOnePow • (compNRDS R M (compNRDS R M (DirectSum.lof R ℕ _ r P)
                      (DirectSum.lof R ℕ _ p K)) (DirectSum.lof R ℕ _ q L) -
                    compNRDS R M (DirectSum.lof R ℕ _ r P) (compNRDS R M (DirectSum.lof R ℕ _ p K)
                      (DirectSum.lof R ℕ _ q L))) := by
              have h3m : ((q : ℤ) - 1) * ((p : ℤ) - 1) = a * b := by ring
              rw [eq_add_of_sub_eq h3, add_comm, h3m]
            have h_ab_ac : (a * (b + c)).negOnePow = (a * b).negOnePow * (a * c).negOnePow := by
              rw [mul_add, Int.negOnePow_add]
            have h_ac_bc : ((a + b) * c).negOnePow = (a * c).negOnePow * (b * c).negOnePow := by
              rw [add_mul, Int.negOnePow_add]
            have h_ab_bc : (b * (a + c)).negOnePow = (a * b).negOnePow * (b * c).negOnePow := by
              rw [mul_add, mul_comm b a, Int.negOnePow_add]
            have ha' : (Int.ofNat p + (-1 : ℤ)) = a := rfl
            have hb' : (Int.ofNat q + (-1 : ℤ)) = b := rfl
            have hcb : c + b = b + c := add_comm c b
            have hba : b + a = a + b := add_comm b a
            have hca : c + a = a + c := add_comm c a
            simp only [ha', hb', show (↑p - 1 : ℤ) = a from rfl,
              show (↑q - 1 : ℤ) = b from rfl, show (↑r - 1 : ℤ) = c from rfl,
              h_ab_ac, h_ac_bc, h_ab_bc, h1', h2', h3', smul_sub, smul_smul]
            rw [hcb, hba, hca, h_ab_ac, h_ac_bc, h_ab_bc]
            rcases Int.units_eq_one_or (a * b).negOnePow with hab | hab <;>
              rcases Int.units_eq_one_or (a * c).negOnePow with hac | hac <;>
              rcases Int.units_eq_one_or (b * c).negOnePow with hbc | hbc <;>
              simp [hab, hac, hbc] <;> abel
        · have hz0 : z = 0 := hz; subst hz0; simp
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp

end BracketNR

end AlternatingMap
