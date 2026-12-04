module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# Gerstenhaber Circle Product, Graded Pre-Lie Structure, and Voronov Derived Brackets

This module develops two foundational constructions in deformation theory and homological algebra
over an arbitrary commutative ring `R` (Gerstenhaber, *Ann. of Math.* **78** (1963), 267–288;
Voronov, *J. Pure Appl. Algebra* **202** (2005), 133–153):

1. **Gerstenhaber circle product and bracket** (`namespace MultilinearMap`): slot insertion
   `compNth` (`compNthLinear`), circle product `gerstenhaberCircle`, total cochain space
   `GerstenhaberCochain R V` with `ℤ`-grading `gerstenhaberGrading R V`, right pre-Lie identity
   `gerstenhaberCircle_preLie`, degree-`(-1)` graded Lie algebra
   `isGradedLieAlgebra_gerstenhaberBracket`, and characteristic-free associative DG Lie algebra
   `isDGLieAlgebra_gerstenhaberBracket_of_assoc`.
2. **Voronov's abelian derived bracket** (`namespace DifferentialGraded`): bracket intertwining
   `map_voronovDerived_eq_bracket`, degree-`0` graded Lie algebra
   `isGradedLieAlgebra_voronovDerived`, and compatible-differential DG Lie algebra
   `isDGLieAlgebra_voronovDerived`.
-/

public section

open scoped DirectSum

universe u v w

namespace MultilinearMap

private lemma update_fin_ne {V : Type v} {N : ℕ} (v : Fin N → V) (p : Fin N) (z : V) {a : ℕ}
    (ha : a < N) (hne : a ≠ p.val) : Function.update v p z ⟨a, ha⟩ = v ⟨a, ha⟩ :=
  Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)) z v

private lemma update_fin_eq {V : Type v} {N : ℕ} (v : Fin N → V) (p : Fin N) (z : V) {a : ℕ}
    (ha : a < N) (heq : a = p.val) : Function.update v p z ⟨a, ha⟩ = z := by
  rw [show (⟨a, ha⟩ : Fin N) = p from Fin.ext heq, Function.update_self]

section CochainOps
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

private def compNthTuple {m n : ℕ} (i : Fin (m + 1))
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (v : Fin (m + n) → V) (k : Fin (m + 1)) : V :=
  if hk : k.val < i.val then v ⟨k.val, by omega⟩
  else if hkeq : k.val = i.val then g (fun j : Fin n ↦ v ⟨i.val + j.val, by omega⟩)
  else v ⟨k.val - 1 + n, by omega⟩

private lemma compNthTuple_update_lt {m n : ℕ} (i : Fin (m + 1))
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + n) → V)
    {p : Fin (m + n)} (hp : p.val < i.val) (z : V) :
    compNthTuple i g (Function.update v p z) =
      Function.update (compNthTuple i g v) ⟨p.val, by omega⟩ z := by
  ext k; rcases eq_or_ne k ⟨p.val, by omega⟩ with rfl | hkp; · simp [compNthTuple, hp]
  rw [Function.update_of_ne hkp]; have hkv : k.val ≠ p.val := fun h ↦ hkp (Fin.ext h)
  dsimp only [compNthTuple]; split_ifs with hk hkeq
  · exact update_fin_ne v p z _ hkv
  · exact congrArg g (funext fun j ↦ update_fin_ne v p z _ (by omega))
  · exact update_fin_ne v p z _ (by omega)

private lemma compNthTuple_update_mid {m n : ℕ} (i : Fin (m + 1))
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + n) → V)
    {p : Fin (m + n)} (hpi : i.val ≤ p.val) (hpn : p.val < i.val + n) (z : V) :
    compNthTuple i g (Function.update v p z) = Function.update (compNthTuple i g v) i
      (g (Function.update (fun j : Fin n ↦ v ⟨i.val + j.val, by omega⟩)
        ⟨p.val - i.val, by omega⟩ z)) := by
  ext k; rcases eq_or_ne k i with rfl | hki
  · simp only [compNthTuple, lt_irrefl, ↓reduceDIte, Function.update_self]
    refine congrArg g (funext fun j ↦ ?_)
    rcases eq_or_ne j ⟨p.val - k.val, by omega⟩ with rfl | hj
    · rw [Function.update_self]; exact update_fin_eq v p z _ (by dsimp; omega)
    · have hjv : j.val ≠ p.val - k.val := fun h ↦ hj (Fin.ext h)
      rw [Function.update_of_ne hj]; exact update_fin_ne v p z _ (by omega)
  · rw [Function.update_of_ne hki]; have hkiv : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
    dsimp only [compNthTuple]; split_ifs with hk <;> exact update_fin_ne v p z _ (by omega)

private lemma compNthTuple_update_ge {m n : ℕ} (i : Fin (m + 1))
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + n) → V)
    {p : Fin (m + n)} (hp : i.val + n ≤ p.val) (z : V) :
    compNthTuple i g (Function.update v p z) =
      Function.update (compNthTuple i g v) ⟨p.val - n + 1, by omega⟩ z := by
  ext k; rcases eq_or_ne k ⟨p.val - n + 1, by omega⟩ with rfl | hkp
  · have hlt : ¬ p.val - n + 1 < i.val := by omega
    have hne : p.val - n + 1 ≠ i.val := by omega
    simp only [compNthTuple, Fin.val_mk, hlt, ↓reduceDIte, hne, Function.update_self]
    exact update_fin_eq v p z _ (by omega)
  · rw [Function.update_of_ne hkp]; have hkv : k.val ≠ p.val - n + 1 := fun h ↦ hkp (Fin.ext h)
    dsimp only [compNthTuple]; split_ifs with hk hkeq
    · exact update_fin_ne v p z _ (by omega)
    · exact congrArg g (funext fun j ↦ update_fin_ne v p z _ (by omega))
    · exact update_fin_ne v p z _ (by omega)

/-- **Slot insertion** `f ∘_i g` of an `n`-multilinear map `g` into slot `i` of `f`. -/
def compNth {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ V) V :=
  MultilinearMap.mk' (fun v ↦ f (compNthTuple i g v))
    (fun v p x y ↦ by
      by_cases hp1 : p.val < i.val
      · rw [compNthTuple_update_lt i g v hp1, compNthTuple_update_lt i g v hp1,
          compNthTuple_update_lt i g v hp1, f.map_update_add]
      · by_cases hp2 : p.val < i.val + n
        · rw [compNthTuple_update_mid i g v (by omega) hp2,
            compNthTuple_update_mid i g v (by omega) hp2,
            compNthTuple_update_mid i g v (by omega) hp2, g.map_update_add, f.map_update_add]
        · rw [compNthTuple_update_ge i g v (by omega), compNthTuple_update_ge i g v (by omega),
            compNthTuple_update_ge i g v (by omega), f.map_update_add])
    (fun v p c x ↦ by
      by_cases hp1 : p.val < i.val
      · rw [compNthTuple_update_lt i g v hp1, compNthTuple_update_lt i g v hp1, f.map_update_smul]
      · by_cases hp2 : p.val < i.val + n
        · rw [compNthTuple_update_mid i g v (by omega) hp2,
            compNthTuple_update_mid i g v (by omega) hp2, g.map_update_smul, f.map_update_smul,
            RingHom.id_apply]
        · rw [compNthTuple_update_ge i g v (by omega), compNthTuple_update_ge i g v (by omega),
            f.map_update_smul])

/-- Definitional characterization of `MultilinearMap.compNth` on tuples. -/
theorem compNth_def {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (v : Fin (m + n) → V) :
    f.compNth i g v = f (fun k : Fin (m + 1) ↦
      if hk : k.val < i.val then v ⟨k.val, by omega⟩
      else if hkeq : k.val = i.val then g (fun j : Fin n ↦ v ⟨i.val + j.val, by omega⟩)
      else v ⟨k.val - 1 + n, by omega⟩) := by unfold compNth compNthTuple; rfl

@[simp, grind =]
theorem compNth_apply {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (v : Fin (m + n) → V) :
    f.compNth i g v = f (fun k : Fin (m + 1) ↦
      if hk : k.val < i.val then v ⟨k.val, by omega⟩
      else if hkeq : k.val = i.val then g (fun j : Fin n ↦ v ⟨i.val + j.val, by omega⟩)
      else v ⟨k.val - 1 + n, by omega⟩) := compNth_def f i g v

@[simp, grind =]
theorem compNth_add_left {m n : ℕ}
    (f₁ f₂ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    (f₁ + f₂).compNth i g = f₁.compNth i g + f₂.compNth i g := by ext v; simp

@[simp, grind =]
theorem compNth_smul_left {m n : ℕ} (c : R)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    (c • f).compNth i g = c • f.compNth i g := by ext v; simp

@[simp, grind =]
theorem compNth_zero_left {m n : ℕ} (i : Fin (m + 1))
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    (0 : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V).compNth i g = 0 := by
  ext v; simp

private lemma compNthTuple_eq_update_self {m n : ℕ} (i : Fin (m + 1))
    (g₁ g₂ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + n) → V) :
    compNthTuple i g₁ v = Function.update (compNthTuple i g₂ v) i
      (g₁ (fun j : Fin n ↦ v ⟨i.val + j.val, by omega⟩)) := by
  ext k; rcases eq_or_ne k i with rfl | hki; · simp [compNthTuple]
  rw [Function.update_of_ne hki]
  simp [compNthTuple, show k.val ≠ i.val from fun h ↦ hki (Fin.ext h)]

@[simp, grind =]
theorem compNth_add_right {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (g₁ g₂ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    f.compNth i (g₁ + g₂) = f.compNth i g₁ + f.compNth i g₂ := by
  ext v; simp only [add_apply]; unfold compNth; simp only [mk'_apply]
  rw [compNthTuple_eq_update_self i (g₁ + g₂) g₁ v, add_apply, f.map_update_add,
    ← compNthTuple_eq_update_self i g₁ g₁ v, ← compNthTuple_eq_update_self i g₂ g₁ v]

@[simp, grind =]
theorem compNth_smul_right {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) (c : R) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    f.compNth i (c • g) = c • f.compNth i g := by
  ext v; simp only [smul_apply]; unfold compNth; simp only [mk'_apply]
  rw [compNthTuple_eq_update_self i (c • g) g v, smul_apply, f.map_update_smul, RingHom.id_apply,
    ← compNthTuple_eq_update_self i g g v]

@[simp, grind =]
theorem compNth_zero_right {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (i : Fin (m + 1)) :
    f.compNth i (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) = 0 := by
  simpa using
    compNth_smul_right f i (0 : R) (0 : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)

/-- `R`-bilinear packaging of `MultilinearMap.compNth` at slot `i`. -/
def compNthLinear {m n : ℕ} (i : Fin (m + 1)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ V) V where
  toFun f := { toFun := f.compNth i, map_add' := compNth_add_right f i,
               map_smul' := compNth_smul_right f i }
  map_add' f₁ f₂ := by ext g v; simp
  map_smul' c f := by ext g v; simp

/-- Pointwise evaluation of `MultilinearMap.compNthLinear`. -/
theorem compNthLinear_def {m n : ℕ} (i : Fin (m + 1))
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    compNthLinear i f g = f.compNth i g := by unfold compNthLinear; rfl

@[simp, grind =]
theorem compNthLinear_apply {m n : ℕ} (i : Fin (m + 1))
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    compNthLinear i f g = f.compNth i g := compNthLinear_def i f g

/-- Inserting `g` into slot `0` of a binary map `f` evaluates as `f ![g (v₀, …), v_n]`. -/
theorem compNth_zero_apply {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (1 + n) → V) :
    f.compNth 0 g v = f ![g (fun j : Fin n ↦ v ⟨j.val, by omega⟩), v ⟨n, by omega⟩] := by
  rw [compNth_apply]; exact congrArg f (funext fun k ↦ by fin_cases k <;> simp)

/-- Inserting `g` into slot `1` of a binary map `f` evaluates as `f ![v₀, g (v₁, …)]`. -/
theorem compNth_one_apply {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (1 + n) → V) :
    f.compNth 1 g v = f ![v ⟨0, by omega⟩, g (fun j : Fin n ↦ v ⟨j.val + 1, by omega⟩)] := by
  rw [compNth_apply]; exact congrArg f (funext fun k ↦ by fin_cases k <;> simp [Nat.add_comm])

/-- **Nested slot composition**: `(f ∘_i g) ∘_{i + j} h = f ∘_i (g ∘_j h)`. -/
theorem compNth_compNth_mid {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) (i : Fin (m + 1)) (j : Fin (n + 1))
    (v : Fin (m + (n + p)) → V) :
    (f.compNth i g).compNth ⟨i.val + j.val, by simp only [Nat.add_eq]; omega⟩ h
        (fun t : Fin ((m + n) + p) ↦ v ⟨t.val, by omega⟩) =
      f.compNth i (g.compNth j h) v := by
  simp only [compNth_apply]; refine congrArg f (funext fun k ↦ ?_)
  by_cases hk : k.val < i.val
  · have hk' : k.val < i.val + j.val := by omega
    simp only [hk, ↓reduceDIte, hk']
  · by_cases hkeq : k.val = i.val
    · simp only [hkeq, lt_irrefl, ↓reduceDIte]; refine congrArg g (funext fun s ↦ ?_)
      by_cases hs : s.val < j.val
      · have hs' : i.val + s.val < i.val + j.val := by omega
        simp only [hs, hs', ↓reduceDIte]
      · by_cases hseq : s.val = j.val
        · simp only [hseq, lt_irrefl, ↓reduceDIte]
          exact congrArg h (funext fun q ↦ congrArg v (Fin.ext (by dsimp; omega)))
        · have hs1 : ¬ i.val + s.val < i.val + j.val := by omega
          have hs2 : i.val + s.val ≠ i.val + j.val := by omega
          simp only [hs, hs1, ↓reduceDIte, hseq, hs2]
          exact congrArg v (Fin.ext (by dsimp; omega))
    · have hk1 : ¬ k.val - 1 + (n + 1) < i.val + j.val := by omega
      have hk2 : k.val - 1 + (n + 1) ≠ i.val + j.val := by omega
      simp only [hk, ↓reduceDIte, hkeq, hk1, hk2]; exact congrArg v (Fin.ext (by dsimp; omega))

/-- **Disjoint slot composition (`i < j`)**: `(f ∘_i g) ∘_{j - 1 + n} h = (f ∘_j h) ∘_i g`. -/
theorem compNth_compNth_lt {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V)
    {i j : Fin (m + 2)} (hij : i.val < j.val) (v : Fin (m + n + p) → V) :
    ((f.compNth i g).domDomCongr (finCongr (by omega : (m + 1) + n = (m + n) + 1))).compNth
        ⟨j.val - 1 + n, by omega⟩ h v =
      (((f.compNth j h).domDomCongr (finCongr (by omega : (m + 1) + p = (m + p) + 1))).compNth
        ⟨i.val, by omega⟩ g) (fun t : Fin ((m + p) + n) ↦ v ⟨t.val, by omega⟩) := by
  simp only [compNth_apply, domDomCongr_apply, finCongr_apply, Fin.val_cast]
  refine congrArg f (funext fun k ↦ ?_)
  by_cases hki : k.val < i.val
  · have hkj : k.val < j.val := by omega
    have hkjn : k.val < j.val - 1 + n := by omega
    simp only [hki, ↓reduceDIte, hkjn, hkj]
  · by_cases hkeqi : k.val = i.val
    · simp only [hkeqi, lt_irrefl, hij, ↓reduceDIte]
      exact congrArg g (funext fun r ↦ by
        have hr : i.val + r.val < j.val - 1 + n := by omega
        simp only [hr, ↓reduceDIte])
    · by_cases hkj : k.val < j.val
      · have hk1 : k.val - 1 + n < j.val - 1 + n := by omega
        simp only [hki, ↓reduceDIte, hkeqi, hk1, hkj]
      · by_cases hkeqj : k.val = j.val
        · have hji1 : ¬ j.val < i.val := by omega
          have hji2 : j.val ≠ i.val := by omega
          simp only [hkeqj, hji1, hji2, lt_irrefl, ↓reduceDIte]
          exact congrArg h (funext fun q ↦ by
            have hq1 : ¬ j.val + q.val < i.val := by omega
            have hq2 : j.val + q.val ≠ i.val := by omega
            simp only [hq1, ↓reduceDIte, hq2]; exact congrArg v (Fin.ext (by dsimp; omega)))
        · have hk1 : ¬ k.val - 1 + n < j.val - 1 + n := by omega
          have hk2 : k.val - 1 + n ≠ j.val - 1 + n := by omega
          have hk3 : ¬ k.val - 1 + p < i.val := by omega
          have hk4 : k.val - 1 + p ≠ i.val := by omega
          simp only [hki, ↓reduceDIte, hkeqi, hkj, hkeqj, hk1, hk2, hk3, hk4]
          exact congrArg v (Fin.ext (by dsimp; omega))

/-- **Disjoint slot composition (`j < i`)**: `(f ∘_i g) ∘_j h = (f ∘_j h) ∘_{i - 1 + p} g`. -/
theorem compNth_compNth_gt {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V)
    {i j : Fin (m + 2)} (hji : j.val < i.val) (v : Fin (m + n + p) → V) :
    ((f.compNth i g).domDomCongr (finCongr (by omega : (m + 1) + n = (m + n) + 1))).compNth
        ⟨j.val, by omega⟩ h v =
      (((f.compNth j h).domDomCongr (finCongr (by omega : (m + 1) + p = (m + p) + 1))).compNth
        ⟨i.val - 1 + p, by omega⟩ g) (fun t : Fin ((m + p) + n) ↦ v ⟨t.val, by omega⟩) := by
  simpa using (compNth_compNth_lt f h g hji (fun t : Fin (m + p + n) ↦ v ⟨t.val, by omega⟩)).symm

/-- Uncast Gerstenhaber circle product on positive left arity `m + 1`. -/
def gerstenhaberCircleSucc {m n : ℕ} :
    MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ V) V :=
  ∑ i : Fin (m + 1), (((i.val : ℤ) * ((n : ℤ) - 1)).negOnePow : ℤˣ) • compNthLinear i

/-- Definitional sum expansion of `MultilinearMap.gerstenhaberCircleSucc`. -/
theorem gerstenhaberCircleSucc_def {m n : ℕ} :
    (gerstenhaberCircleSucc : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ V) V) =
      ∑ i : Fin (m + 1), (((i.val : ℤ) * ((n : ℤ) - 1)).negOnePow : ℤˣ) • compNthLinear i := by
  unfold gerstenhaberCircleSucc; rfl

@[simp, grind =]
theorem gerstenhaberCircleSucc_apply {m n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + n) → V) :
    gerstenhaberCircleSucc f g v =
      ∑ i : Fin (m + 1), (((i.val : ℤ) * ((n : ℤ) - 1)).negOnePow : ℤˣ) • f.compNth i g v := by
  simp [gerstenhaberCircleSucc_def, LinearMap.sum_apply, sum_apply]

/-- **Gerstenhaber circle product** `f ∘ g`, vanishing at `m = 0` and signed slot sum for `m ≥ 1`.
-/
def gerstenhaberCircle {m n : ℕ} :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (m + n - 1) ↦ V) V :=
  match m with
  | 0 => 0
  | m' + 1 =>
    { toFun := fun f ↦
        (domDomCongrLinearEquiv R (RingHom.id R) V V
          (finCongr (by omega : m' + n = m' + 1 + n - 1))).toLinearMap ∘ₗ gerstenhaberCircleSucc f
      map_add' := fun f₁ f₂ ↦ by ext g v; simp
      map_smul' := fun c f ↦ by ext g v; simp }

/-- Definitional formula for `MultilinearMap.gerstenhaberCircle` on positive left arity. -/
theorem gerstenhaberCircle_def {m n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    gerstenhaberCircle f g =
      (gerstenhaberCircleSucc f g).domDomCongr (finCongr (by omega : m + n = m + 1 + n - 1)) := by
  unfold gerstenhaberCircle; rfl

@[simp, grind =]
theorem gerstenhaberCircle_zero_left {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) : gerstenhaberCircle f g = 0 := by
  unfold gerstenhaberCircle; rfl

@[simp, grind =]
theorem gerstenhaberCircle_succ_apply {m n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) (v : Fin (m + 1 + n - 1) → V) :
    gerstenhaberCircle f g v = ∑ i : Fin (m + 1),
      (((i.val : ℤ) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
        f.compNth i g (fun k : Fin (m + n) ↦ v ⟨k.val, by omega⟩) := by
  rw [gerstenhaberCircle_def, domDomCongr_apply, gerstenhaberCircleSucc_apply]; rfl

/-- Binary circle formula `(μ₁ ∘ μ₂)(v₀, v₁, v₂) = μ₁(μ₂(v₀, v₁), v₂) - μ₁(v₀, μ₂(v₁, v₂))`. -/
theorem gerstenhaberCircle_two_apply (μ₁ μ₂ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V)
    (v : Fin 3 → V) :
    gerstenhaberCircle μ₁ μ₂ v = μ₁ ![μ₂ ![v 0, v 1], v 2] - μ₁ ![v 0, μ₂ ![v 1, v 2]] := by
  rw [gerstenhaberCircle_succ_apply (m := 1) (n := 2), Fin.sum_univ_two]
  have h0 : (fun j : Fin 2 ↦ v ⟨j.val, by omega⟩) = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  have h1 : (fun j : Fin 2 ↦ v ⟨j.val + 1, by omega⟩) = ![v 1, v 2] := by
    ext j; fin_cases j <;> rfl
  rw [compNth_zero_apply, compNth_one_apply, h0, h1]
  change (0 : ℤ).negOnePow • μ₁ ![μ₂ ![v 0, v 1], v 2] +
    (1 : ℤ).negOnePow • μ₁ ![v 0, μ₂ ![v 1, v 2]] = _; simp [sub_eq_add_neg]

/-- Binary self-circle formula `(μ ∘ μ)(v₀, v₁, v₂) = μ(μ(v₀, v₁), v₂) - μ(v₀, μ(v₁, v₂))`. -/
theorem gerstenhaberCircle_two_self_apply (μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V)
    (v : Fin 3 → V) :
    gerstenhaberCircle μ μ v = μ ![μ ![v 0, v 1], v 2] - μ ![v 0, μ ![v 1, v 2]] :=
  gerstenhaberCircle_two_apply μ μ v

/-- A binary multilinear map `μ` satisfies `gerstenhaberCircle μ μ = 0` iff `μ` is associative. -/
theorem gerstenhaberCircle_self_eq_zero_iff
    (μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V) :
    gerstenhaberCircle μ μ = 0 ↔ ∀ x y z : V, μ ![μ ![x, y], z] = μ ![x, μ ![y, z]] := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hv : gerstenhaberCircle μ μ ![x, y, z] = 0 := by simp [h]
    rw [gerstenhaberCircle_two_self_apply, sub_eq_zero] at hv; simpa using hv
  · ext v; rw [gerstenhaberCircle_two_self_apply, zero_apply, h (v 0) (v 1) (v 2), sub_self]

/-- Two associative binary maps `μ₁, μ₂` have associative sum iff `μ₁ ∘ μ₂ + μ₂ ∘ μ₁ = 0`. -/
theorem gerstenhaberCircle_add_eq_zero_iff
    {μ₁ μ₂ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V}
    (h₁ : gerstenhaberCircle μ₁ μ₁ = 0) (h₂ : gerstenhaberCircle μ₂ μ₂ = 0) :
    gerstenhaberCircle (μ₁ + μ₂) (μ₁ + μ₂) = 0 ↔
      gerstenhaberCircle μ₁ μ₂ + gerstenhaberCircle μ₂ μ₁ = 0 := by
  simp only [map_add, LinearMap.add_apply, h₁, h₂, zero_add, add_zero]
  rw [add_comm (gerstenhaberCircle μ₂ μ₁)]

end CochainOps

/-- Total space `⨁ n : ℕ, MultilinearMap R (fun _ : Fin n ↦ V) V` of multilinear cochains. -/
abbrev GerstenhaberCochain (R : Type u) (V : Type v)
    [CommRing R] [AddCommGroup V] [Module R V] : Type v :=
  ⨁ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V

private abbrev cochainLof (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V →ₗ[R] GerstenhaberCochain R V :=
  DirectSum.lof R ℕ (fun k ↦ MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V) n

section TotalCircleAndGrading
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

private lemma lof_domDomCongr_finCongr {a b : ℕ} (h : a = b)
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin a ↦ V) V) :
    cochainLof R V b (F.domDomCongr (finCongr h)) = cochainLof R V a F := by subst h; congr 1

private lemma lof_eq_of_eval_eq {a b : ℕ} (h : a = b)
    {F : MultilinearMap (RingHom.id R) (fun _ : Fin a ↦ V) V}
    {G : MultilinearMap (RingHom.id R) (fun _ : Fin b ↦ V) V}
    (heval : ∀ v : Fin b → V, F (fun t : Fin a ↦ v ⟨t.val, by omega⟩) = G v) :
    cochainLof R V a F = cochainLof R V b G := by subst h; congr 1; ext v; exact heval v

/-- Total `R`-bilinear Gerstenhaber circle product on `GerstenhaberCochain R V`. -/
def gerstenhaberTotalCircle :
    GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V :=
  DirectSum.toModule R ℕ (GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V) fun m ↦
    match m with
    | 0 => 0
    | m' + 1 =>
      { toFun := fun f ↦ DirectSum.toModule R ℕ (GerstenhaberCochain R V) fun n ↦
          cochainLof R V (m' + n) ∘ₗ gerstenhaberCircleSucc f
        map_add' := fun f₁ f₂ ↦ DirectSum.linearMap_ext R fun n ↦ by ext g; simp
        map_smul' := fun c f ↦ DirectSum.linearMap_ext R fun n ↦ by ext g; simp }

/-- Definitional `DirectSum.toModule` formula for `MultilinearMap.gerstenhaberTotalCircle`. -/
theorem gerstenhaberTotalCircle_def :
    (gerstenhaberTotalCircle :
      GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V) =
      DirectSum.toModule R ℕ (GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V) fun m ↦
        match m with
        | 0 => 0
        | m' + 1 =>
          { toFun := fun f ↦ DirectSum.toModule R ℕ (GerstenhaberCochain R V) fun n ↦
              DirectSum.lof R ℕ _ (m' + n) ∘ₗ gerstenhaberCircleSucc f
            map_add' := fun f₁ f₂ ↦ DirectSum.linearMap_ext R fun n ↦ by ext g; simp
            map_smul' := fun c f ↦ DirectSum.linearMap_ext R fun n ↦ by ext g; simp } := by
  unfold gerstenhaberTotalCircle cochainLof; rfl

@[simp, grind =]
theorem gerstenhaberTotalCircle_lof_zero_left
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ V) V)
    (y : GerstenhaberCochain R V) :
    gerstenhaberTotalCircle (DirectSum.lof R ℕ _ 0 f) y = 0 := by
  simp [gerstenhaberTotalCircle_def]

@[simp, grind =]
theorem gerstenhaberTotalCircle_lof_succ_left {m n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    gerstenhaberTotalCircle (DirectSum.lof R ℕ _ (m + 1) f) (DirectSum.lof R ℕ _ n g) =
      DirectSum.lof R ℕ _ (m + n) (gerstenhaberCircleSucc f g) := by
  simp [gerstenhaberTotalCircle_def]

/-- Compatibility between `gerstenhaberTotalCircle` and `gerstenhaberCircle` on all arities. -/
theorem gerstenhaberTotalCircle_lof {m n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    gerstenhaberTotalCircle (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      if m = 0 then 0 else DirectSum.lof R ℕ _ (m + n - 1) (gerstenhaberCircle f g) := by
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, gerstenhaberTotalCircle_lof_succ_left,
      gerstenhaberCircle_def]
    exact (lof_domDomCongr_finCongr (by omega : m' + n = m' + 1 + n - 1) _).symm

end TotalCircleAndGrading

/-- Internal `ℤ`-grading on `GerstenhaberCochain R V` (`⊥` for `p < 0`, range of `lof p.toNat` for
`0 ≤ p`). -/
def gerstenhaberGrading (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℤ) : Submodule R (GerstenhaberCochain R V) :=
  if p < 0 then ⊥ else LinearMap.range (DirectSum.lof R ℕ _ p.toNat)

/-- Definitional characterization of `MultilinearMap.gerstenhaberGrading`. -/
theorem gerstenhaberGrading_def (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] (p : ℤ) : gerstenhaberGrading R V p =
      if p < 0 then ⊥ else LinearMap.range (DirectSum.lof R ℕ _ p.toNat) := by
  unfold gerstenhaberGrading; rfl

section GradingLemmas
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

@[simp, grind =]
theorem gerstenhaberGrading_of_neg {p : ℤ} (hp : p < 0) :
    gerstenhaberGrading R V p = ⊥ := by simp [gerstenhaberGrading_def, hp]

@[simp, grind =]
theorem gerstenhaberGrading_natCast (n : ℕ) :
    gerstenhaberGrading R V (n : ℤ) = LinearMap.range (DirectSum.lof R ℕ _ n) := by
  simp [gerstenhaberGrading_def]

/-- Every `n`-cochain `DirectSum.lof R ℕ _ n f` lies in `gerstenhaberGrading R V (n : ℤ)`. -/
theorem lof_mem_gerstenhaberGrading (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    DirectSum.lof R ℕ _ n f ∈ gerstenhaberGrading R V (n : ℤ) := by
  rw [gerstenhaberGrading_natCast]; exact LinearMap.mem_range_self _ f

theorem mem_gerstenhaberGrading_iff {p : ℤ} {x : GerstenhaberCochain R V} :
    x ∈ gerstenhaberGrading R V p ↔ (p < 0 ∧ x = 0) ∨
      ∃ (n : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V),
        (n : ℤ) = p ∧ DirectSum.lof R ℕ _ n f = x := by
  rw [gerstenhaberGrading_def]; split_ifs with hp
  · refine ⟨fun hx ↦ Or.inl ⟨hp, (Submodule.mem_bot R).mp hx⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨n, _, hnp, _⟩); · exact Submodule.zero_mem _
    omega
  · push Not at hp
    refine ⟨fun ⟨f, hf⟩ ↦ Or.inr ⟨p.toNat, f, Int.toNat_of_nonneg hp, hf⟩, ?_⟩
    rintro (⟨hlt, _⟩ | ⟨n, f, hnp, rfl⟩); · omega
    subst hnp; simp

/-- Canonical `DirectSum.Decomposition` of `GerstenhaberCochain R V` by arity. -/
instance instDecompositionGerstenhaberGrading :
    DirectSum.Decomposition (gerstenhaberGrading R V) :=
  DirectSum.Decomposition.ofLinearMap (ℳ := gerstenhaberGrading R V)
    (DirectSum.toModule R ℕ (⨁ p : ℤ, gerstenhaberGrading R V p) fun n ↦
      DirectSum.lof R ℤ (fun p : ℤ ↦ gerstenhaberGrading R V p) (n : ℤ) ∘ₗ
        (DirectSum.lof R ℕ _ n).codRestrict (gerstenhaberGrading R V (n : ℤ))
          (lof_mem_gerstenhaberGrading n))
    (DirectSum.linearMap_ext R fun n ↦ by ext f; simp)
    (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rcases mem_gerstenhaberGrading_iff.mp hx with ⟨_, rfl⟩ | ⟨n, f, rfl, rfl⟩
      · simp [show (⟨0, hx⟩ : gerstenhaberGrading R V p) = 0 from rfl]
      · simp; rfl)

/-- Homogeneous degree rule for `gerstenhaberTotalCircle`. -/
theorem gerstenhaberTotalCircle_mem {m n : ℤ} {x y : GerstenhaberCochain R V}
    (hx : x ∈ gerstenhaberGrading R V m) (hy : y ∈ gerstenhaberGrading R V n) :
    gerstenhaberTotalCircle x y ∈ gerstenhaberGrading R V (m + n - 1) := by
  rcases mem_gerstenhaberGrading_iff.mp hx with ⟨_, rfl⟩ | ⟨a, f, rfl, rfl⟩; · simp
  rcases mem_gerstenhaberGrading_iff.mp hy with ⟨_, rfl⟩ | ⟨b, g, rfl, rfl⟩; · simp
  cases a with
  | zero => simp
  | succ a' =>
    rw [gerstenhaberTotalCircle_lof_succ_left,
      show ((a' + 1 : ℕ) : ℤ) + (b : ℤ) - 1 = ((a' + b : ℕ) : ℤ) by omega]
    exact lof_mem_gerstenhaberGrading (a' + b) (gerstenhaberCircleSucc f g)

private lemma sum_fin_trichotomy {M : Type*} [AddCommMonoid M] {m n : ℕ} (i : Fin (m + 2))
    (φ : Fin ((m + n) + 1) → M) :
    ∑ k : Fin ((m + n) + 1), φ k =
      (∑ j : Fin (m + 2), if hji : j.val < i.val then φ ⟨j.val, by omega⟩ else 0) +
      (∑ r : Fin n, φ ⟨i.val + r.val, by omega⟩) +
      (∑ j : Fin (m + 2), if hij : i.val < j.val then φ ⟨j.val - 1 + n, by omega⟩ else 0) := by
  let S₁ := Finset.univ.filter (fun k : Fin ((m + n) + 1) ↦ k.val < i.val)
  let S₂ := Finset.univ.filter (fun k : Fin ((m + n) + 1) ↦ i.val ≤ k.val ∧ k.val < i.val + n)
  let S₃ := Finset.univ.filter (fun k : Fin ((m + n) + 1) ↦ i.val + n ≤ k.val)
  have huniv : (Finset.univ : Finset (Fin ((m + n) + 1))) = S₁ ∪ S₂ ∪ S₃ := by
    ext k; dsimp only [S₁, S₂, S₃]
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega⟩
  rw [huniv, Finset.sum_union hd123, Finset.sum_union hd12]
  have h₁ : ∑ k ∈ S₁, φ k =
      ∑ j : Fin (m + 2), if hji : j.val < i.val then φ ⟨j.val, by omega⟩ else 0 := by
    let ψ : Fin (m + 2) → M := fun j ↦ if hji : j.val < i.val then φ ⟨j.val, by omega⟩ else 0
    have hψ : (∑ j : Fin (m + 2), ψ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val < i.val), ψ j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [ψ, hj, ↓reduceDIte]
    rw [hψ]
    exact Finset.sum_bij (fun k hk ↦ ⟨k.val, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
      (fun k hk ↦ by simp only [ψ, (Finset.mem_filter.mp hk).2, ↓reduceDIte])
  have h₂ : ∑ k ∈ S₂, φ k = ∑ r : Fin n, φ ⟨i.val + r.val, by omega⟩ :=
    Finset.sum_bij (fun k hk ↦ ⟨k.val - i.val, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun r _ ↦ ⟨⟨i.val + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [S₂]; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ congrArg φ (Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)))
  have h₃ : ∑ k ∈ S₃, φ k =
      ∑ j : Fin (m + 2), if hij : i.val < j.val then φ ⟨j.val - 1 + n, by omega⟩ else 0 := by
    let ψ : Fin (m + 2) → M := fun j ↦
      if hij : i.val < j.val then φ ⟨j.val - 1 + n, by omega⟩ else 0
    have hψ : (∑ j : Fin (m + 2), ψ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val), ψ j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [ψ, hj, ↓reduceDIte]
    rw [hψ]
    exact Finset.sum_bij
      (fun k hk ↦ ⟨k.val - n + 1, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hk).2; dsimp; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.val - 1 + n, by have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; dsimp [S₃]; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2; have hij : i.val < k.val - n + 1 := by omega
        simp only [ψ, hij, ↓reduceDIte]; exact congrArg φ (Fin.ext (by dsimp; omega)))
  rw [h₁, h₂, h₃]

private def disjointUpperSum {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) :
    GerstenhaberCochain R V :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
    if hij : i.val < j.val then
      (((i.val : ℤ) * ((n : ℤ) - 1) + ((j.val - 1 + n : ℕ) : ℤ) * ((p : ℤ) - 1)).negOnePow : ℤˣ) •
        cochainLof R V ((m + n) + p) (((f.compNth i g).domDomCongr
          (finCongr (by omega : (m + 1) + n = (m + n) + 1))).compNth ⟨j.val - 1 + n, by omega⟩ h)
    else 0

private def disjointLowerSum {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) :
    GerstenhaberCochain R V :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
    if hji : j.val < i.val then
      (((i.val : ℤ) * ((n : ℤ) - 1) + (j.val : ℤ) * ((p : ℤ) - 1)).negOnePow : ℤˣ) •
        cochainLof R V ((m + n) + p) (((f.compNth i g).domDomCongr
          (finCongr (by omega : (m + 1) + n = (m + n) + 1))).compNth ⟨j.val, by omega⟩ h)
    else 0

private lemma disjointUpperSum_eq_smul_lowerSum {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) :
    disjointUpperSum f g h =
      ((((n : ℤ) - 1) * ((p : ℤ) - 1)).negOnePow : ℤˣ) • disjointLowerSum f h g := by
  unfold disjointUpperSum disjointLowerSum
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hij
  · rw [smul_smul, ← Int.negOnePow_add]
    have hsign : (((n : ℤ) - 1) * ((p : ℤ) - 1) +
        ((j.val : ℤ) * ((p : ℤ) - 1) + (i.val : ℤ) * ((n : ℤ) - 1))).negOnePow =
        ((i.val : ℤ) * ((n : ℤ) - 1) + ((j.val - 1 + n : ℕ) : ℤ) * ((p : ℤ) - 1)).negOnePow := by
      have hj1 : ((j.val - 1 + n : ℕ) : ℤ) = (j.val : ℤ) - 1 + (n : ℤ) := by omega
      rw [hj1, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
    rw [hsign]; congr 1; symm
    exact lof_eq_of_eval_eq (by omega) fun v ↦
      (compNth_compNth_lt f g h hij (fun t : Fin (m + n + p) ↦ v ⟨t.val, by omega⟩)).symm
  · simp

private lemma domDomCongr_sum_zsmul {a b n : ℕ} (h : a = b) (s : Fin n → ℤˣ)
    (F : Fin n → MultilinearMap (RingHom.id R) (fun _ : Fin a ↦ V) V) :
    (∑ i : Fin n, s i • F i).domDomCongr (finCongr h) =
      ∑ i : Fin n, s i • (F i).domDomCongr (finCongr h) := by
  ext v; simp [domDomCongr_apply, sum_apply]

private lemma compNth_sum_zsmul_left {a b n : ℕ} (s : Fin n → ℤˣ)
    (F : Fin n → MultilinearMap (RingHom.id R) (fun _ : Fin (a + 1) ↦ V) V) (k : Fin (a + 1))
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin b ↦ V) V) :
    (∑ i : Fin n, s i • F i).compNth k h = ∑ i : Fin n, s i • (F i).compNth k h := by
  ext v; simp [sum_apply, Units.smul_def]

private lemma compNth_sum_zsmul_right {a b n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (a + 1) ↦ V) V) (k : Fin (a + 1))
    (s : Fin n → ℤˣ)
    (G : Fin n → MultilinearMap (RingHom.id R) (fun _ : Fin b ↦ V) V) :
    f.compNth k (∑ r : Fin n, s r • G r) = ∑ r : Fin n, s r • f.compNth k (G r) := by
  rw [← compNthLinear_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [LinearMap.map_smul_of_tower, compNthLinear_apply]

private lemma associator_lof_succ_succ {m n p : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 2) ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) :
    gerstenhaberTotalCircle
        (gerstenhaberTotalCircle (cochainLof R V (m + 2) f) (cochainLof R V n g))
        (cochainLof R V p h) -
      gerstenhaberTotalCircle (cochainLof R V (m + 2) f)
        (gerstenhaberTotalCircle (cochainLof R V n g) (cochainLof R V p h)) =
      disjointUpperSum f g h + disjointLowerSum f g h := by
  have hcast : (m + 1) + n = (m + n) + 1 := by omega
  have hlhs : gerstenhaberTotalCircle
      (gerstenhaberTotalCircle (cochainLof R V (m + 2) f) (cochainLof R V n g))
      (cochainLof R V p h) = ∑ i : Fin (m + 2), ∑ k : Fin ((m + n) + 1),
        (((i.val : ℤ) * ((n : ℤ) - 1) + (k.val : ℤ) * ((p : ℤ) - 1)).negOnePow : ℤˣ) •
          cochainLof R V ((m + n) + p)
            (((f.compNth i g).domDomCongr (finCongr hcast)).compNth k h) := by
    rw [gerstenhaberTotalCircle_lof_succ_left (m := m + 1),
      ← lof_domDomCongr_finCongr hcast (gerstenhaberCircleSucc f g),
      gerstenhaberTotalCircle_lof_succ_left (m := m + n), gerstenhaberCircleSucc_def,
      gerstenhaberCircleSucc_def]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, compNthLinear_apply]
    rw [domDomCongr_sum_zsmul]
    simp only [compNth_sum_zsmul_left, Finset.smul_sum, smul_smul, ← Int.negOnePow_add,
      _root_.map_sum, LinearMap.map_smul_of_tower]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [add_comm ((k.val : ℤ) * ((p : ℤ) - 1))]
  have hrhs : gerstenhaberTotalCircle (cochainLof R V (m + 2) f)
      (gerstenhaberTotalCircle (cochainLof R V n g) (cochainLof R V p h)) =
      ∑ i : Fin (m + 2), ∑ r : Fin n,
        (((i.val : ℤ) * ((n : ℤ) - 1) +
          ((i.val + r.val : ℕ) : ℤ) * ((p : ℤ) - 1)).negOnePow : ℤˣ) •
          cochainLof R V ((m + n) + p) (((f.compNth i g).domDomCongr
            (finCongr hcast)).compNth ⟨i.val + r.val, by omega⟩ h) := by
    cases n with
    | zero => simp [cochainLof]
    | succ n' =>
      rw [gerstenhaberTotalCircle_lof_succ_left, gerstenhaberTotalCircle_lof_succ_left,
        gerstenhaberCircleSucc_def, gerstenhaberCircleSucc_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, compNthLinear_apply, smul_smul,
        ← Int.negOnePow_add, _root_.map_sum, LinearMap.map_smul_of_tower]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      have hsign :
          ((i.val : ℤ) * (((n' + p : ℕ) : ℤ) - 1) + (r.val : ℤ) * ((p : ℤ) - 1)).negOnePow =
            ((i.val : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1) +
              ((i.val + r.val : ℕ) : ℤ) * ((p : ℤ) - 1)).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨0, by push_cast; ring⟩
      rw [hsign]; congr 1; symm
      exact lof_eq_of_eval_eq (by omega) fun v ↦ by
        simpa [domDomCongr_apply, finCongr_apply] using compNth_compNth_mid f g h i r v
  rw [hlhs, hrhs, ← Finset.sum_sub_distrib]; unfold disjointUpperSum disjointLowerSum
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fin_trichotomy i]; abel

private lemma associator_lof_one {n p : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V)
    (h : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ V) V) :
    gerstenhaberTotalCircle (gerstenhaberTotalCircle (cochainLof R V 1 f) (cochainLof R V n g))
        (cochainLof R V p h) -
      gerstenhaberTotalCircle (cochainLof R V 1 f)
        (gerstenhaberTotalCircle (cochainLof R V n g) (cochainLof R V p h)) = 0 := by
  cases n with
  | zero => simp [cochainLof]
  | succ n' =>
    let fCompG : MultilinearMap (RingHom.id R) (fun _ : Fin (n' + 1) ↦ V) V :=
      (f.compNth 0 g).domDomCongr (finCongr (Nat.zero_add (n' + 1)))
    have hfg : gerstenhaberTotalCircle (cochainLof R V 1 f) (cochainLof R V (n' + 1) g) =
        cochainLof R V (n' + 1) fCompG := by
      rw [cochainLof, cochainLof, gerstenhaberTotalCircle_lof_succ_left (m := 0)]
      exact lof_eq_of_eval_eq (Nat.zero_add (n' + 1)) fun v ↦ by
        rw [gerstenhaberCircleSucc_apply, Fin.sum_univ_one]
        simp [fCompG, domDomCongr_apply, finCongr_apply]
    rw [hfg, cochainLof, cochainLof, cochainLof, gerstenhaberTotalCircle_lof_succ_left (m := n'),
      gerstenhaberTotalCircle_lof_succ_left (m := n'),
      gerstenhaberTotalCircle_lof_succ_left (m := 0), sub_eq_zero]
    refine lof_eq_of_eval_eq (Nat.zero_add (n' + p)).symm fun v ↦ ?_
    rw [gerstenhaberCircleSucc_apply fCompG h, gerstenhaberCircleSucc_apply f, Fin.sum_univ_one]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Int.negOnePow_zero, one_smul]
    rw [gerstenhaberCircleSucc_def (m := n') (n := p)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, compNthLinear_apply]
    rw [compNth_sum_zsmul_right, sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_apply]; congr 1; simp [fCompG, domDomCongr_apply, finCongr_apply, compNth_apply]

/-- Characteristic-free right self-circle identity `(x ∘ y) ∘ y = x ∘ (y ∘ y)` whenever `y` is
homogeneous of odd shifted degree `n - 1` (even arity `n`, in particular `n = 2`). -/
theorem gerstenhaberTotalCircle_self_right_of_odd {n : ℤ} (hn : Odd (n - 1))
    (x : GerstenhaberCochain R V) {y : GerstenhaberCochain R V}
    (hy : y ∈ gerstenhaberGrading R V n) :
    gerstenhaberTotalCircle (gerstenhaberTotalCircle x y) y =
      gerstenhaberTotalCircle x (gerstenhaberTotalCircle y y) := by
  rcases mem_gerstenhaberGrading_iff.mp hy with ⟨_, rfl⟩ | ⟨b, g, rfl, rfl⟩; · simp
  induction x using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | of a f =>
    rw [← DirectSum.lof_eq_of R ℕ, ← sub_eq_zero]
    match a with
    | 0 => simp
    | 1 => exact associator_lof_one f g g
    | m + 2 =>
      change gerstenhaberTotalCircle (gerstenhaberTotalCircle (cochainLof R V (m + 2) f)
          (cochainLof R V b g)) (cochainLof R V b g) -
        gerstenhaberTotalCircle (cochainLof R V (m + 2) f)
          (gerstenhaberTotalCircle (cochainLof R V b g) (cochainLof R V b g)) = 0
      rw [associator_lof_succ_succ f g g, disjointUpperSum_eq_smul_lowerSum f g g,
        Int.negOnePow_odd _ (hn.mul hn), Units.neg_smul, one_smul, neg_add_cancel]

/-- **Right pre-Lie associator identity** for the Gerstenhaber circle product on homogeneous
multilinear cochains over any commutative ring `R`. -/
theorem gerstenhaberCircle_preLie {m n p : ℤ} {x y z : GerstenhaberCochain R V}
    (hx : x ∈ gerstenhaberGrading R V m) (hy : y ∈ gerstenhaberGrading R V n)
    (hz : z ∈ gerstenhaberGrading R V p) :
    gerstenhaberTotalCircle (gerstenhaberTotalCircle x y) z -
        gerstenhaberTotalCircle x (gerstenhaberTotalCircle y z) =
      (((n - 1) * (p - 1)).negOnePow : ℤˣ) •
        (gerstenhaberTotalCircle (gerstenhaberTotalCircle x z) y -
          gerstenhaberTotalCircle x (gerstenhaberTotalCircle z y)) := by
  rcases mem_gerstenhaberGrading_iff.mp hx with ⟨_, rfl⟩ | ⟨a, f, rfl, rfl⟩; · simp
  rcases mem_gerstenhaberGrading_iff.mp hy with ⟨_, rfl⟩ | ⟨b, g, rfl, rfl⟩; · simp
  rcases mem_gerstenhaberGrading_iff.mp hz with ⟨_, rfl⟩ | ⟨c, h, rfl, rfl⟩; · simp
  change gerstenhaberTotalCircle
      (gerstenhaberTotalCircle (cochainLof R V a f) (cochainLof R V b g)) (cochainLof R V c h) -
    gerstenhaberTotalCircle (cochainLof R V a f)
      (gerstenhaberTotalCircle (cochainLof R V b g) (cochainLof R V c h)) =
    (((b : ℤ) - 1) * ((c : ℤ) - 1)).negOnePow •
      (gerstenhaberTotalCircle (gerstenhaberTotalCircle (cochainLof R V a f) (cochainLof R V c h))
        (cochainLof R V b g) - gerstenhaberTotalCircle (cochainLof R V a f)
          (gerstenhaberTotalCircle (cochainLof R V c h) (cochainLof R V b g)))
  match a with
  | 0 => simp [cochainLof]
  | 1 => rw [associator_lof_one f g h, associator_lof_one f h g, smul_zero]
  | m' + 2 =>
    rw [associator_lof_succ_succ f g h, associator_lof_succ_succ f h g,
      disjointUpperSum_eq_smul_lowerSum f g h, disjointUpperSum_eq_smul_lowerSum f h g, smul_add,
      smul_smul, mul_comm ((c : ℤ) - 1) ((b : ℤ) - 1), Int.units_mul_self, one_smul, add_comm]

end GradingLemmas

/-- The **Gerstenhaber bracket** `[x, y]_G` on `GerstenhaberCochain R V`, extending
`f ∘ g - (-1)^((m - 1)(n - 1)) • (g ∘ f)` bilinearly from arity-homogeneous cochains. -/
def gerstenhaberBracket (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :
    GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V :=
  DirectSum.toModule R ℕ (GerstenhaberCochain R V →ₗ[R] GerstenhaberCochain R V) fun m ↦
    { toFun := fun f ↦ DirectSum.toModule R ℕ (GerstenhaberCochain R V) fun n ↦
        { toFun := fun g ↦
            gerstenhaberTotalCircle (cochainLof R V m f) (cochainLof R V n g) -
              ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
                gerstenhaberTotalCircle (cochainLof R V n g) (cochainLof R V m f)
          map_add' := fun g₁ g₂ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel
          map_smul' := fun c g ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub, Units.smul_def,
              smul_comm (_ : ℤ) c] }
      map_add' := fun f₁ f₂ ↦ DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, map_add, smul_add]; abel
      map_smul' := fun c f ↦ DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub, Units.smul_def,
          smul_comm (_ : ℤ) c] }

section BracketLemmas
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Definitional formula for `gerstenhaberBracket` on `DirectSum.lof` generators. -/
theorem gerstenhaberBracket_def {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    gerstenhaberBracket R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      gerstenhaberTotalCircle (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) -
        ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
          gerstenhaberTotalCircle (DirectSum.lof R ℕ _ n g) (DirectSum.lof R ℕ _ m f) := by
  unfold gerstenhaberBracket cochainLof; simp

@[simp, grind =]
theorem gerstenhaberBracket_lof {m n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) V)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) V) :
    gerstenhaberBracket R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      gerstenhaberTotalCircle (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) -
        ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
          gerstenhaberTotalCircle (DirectSum.lof R ℕ _ n g) (DirectSum.lof R ℕ _ m f) :=
  gerstenhaberBracket_def f g

/-- Formula for `gerstenhaberBracket` on homogeneous elements. -/
theorem gerstenhaberBracket_of_mem {p q : ℤ} {x y : GerstenhaberCochain R V}
    (hx : x ∈ gerstenhaberGrading R V p) (hy : y ∈ gerstenhaberGrading R V q) :
    gerstenhaberBracket R V x y =
      gerstenhaberTotalCircle x y -
        (((p - 1) * (q - 1)).negOnePow : ℤˣ) • gerstenhaberTotalCircle y x := by
  rcases mem_gerstenhaberGrading_iff.mp hx with ⟨_, rfl⟩ | ⟨m, f, rfl, rfl⟩; · simp
  rcases mem_gerstenhaberGrading_iff.mp hy with ⟨_, rfl⟩ | ⟨n, g, rfl, rfl⟩; · simp
  exact gerstenhaberBracket_lof f g

private lemma gerstenhaberBracket_mem_sub_one {p q : ℤ} {x y : GerstenhaberCochain R V}
    (hx : x ∈ gerstenhaberGrading R V p) (hy : y ∈ gerstenhaberGrading R V q) :
    gerstenhaberBracket R V x y ∈ gerstenhaberGrading R V (p + q - 1) := by
  rw [gerstenhaberBracket_of_mem hx hy, Units.smul_def]
  have hyx := gerstenhaberTotalCircle_mem hy hx; rw [add_comm q p] at hyx
  exact sub_mem (gerstenhaberTotalCircle_mem hx hy) (zsmul_mem hyx _)

private lemma preLie_jacobi_comb {G : Type*} [AddCommGroup G]
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : G) (hX : a₁ - a₂ - (a₃ - a₄) = 0)
    (hY : b₁ - b₂ - (b₃ - b₄) = 0) (hZ : c₁ - c₂ - (c₃ - c₄) = 0) :
    a₂ - a₄ - (b₃ - c₃) = a₁ - b₁ - (c₂ - c₄) + (b₂ - b₄ - (a₃ - c₁)) := by
  refine sub_eq_zero.mp ?_
  calc a₂ - a₄ - (b₃ - c₃) - (a₁ - b₁ - (c₂ - c₄) + (b₂ - b₄ - (a₃ - c₁)))
      = -(a₁ - a₂ - (a₃ - a₄)) + (b₁ - b₂ - (b₃ - b₄)) - (c₁ - c₂ - (c₃ - c₄)) := by abel
    _ = 0 := by rw [hX, hY, hZ]; abel

private lemma npow_eq (a b k : ℤ) (h : a - b = k + k) : a.negOnePow = b.negOnePow := by
  rw [Int.negOnePow_eq_iff]; exact ⟨k, h⟩

end BracketLemmas

/-- **Gerstenhaber's graded Lie algebra theorem**: `gerstenhaberBracket R V` makes
`GerstenhaberCochain R V` a shifted graded Lie algebra of degree `-1`. -/
theorem isGradedLieAlgebra_gerstenhaberBracket (R : Type u) (V : Type v)
    [CommRing R] [AddCommGroup V] [Module R V] :
    TauCeti.IsGradedLieAlgebra (gerstenhaberGrading R V) (-1) (gerstenhaberBracket R V) where
  bracket_mem {p q x y} hx hy := by
    simpa only [sub_eq_add_neg] using gerstenhaberBracket_mem_sub_one hx hy
  skew {p q x y} hx hy := by
    simp only [← sub_eq_add_neg, gerstenhaberBracket_of_mem hy hx,
      gerstenhaberBracket_of_mem hx hy, smul_sub, smul_smul]
    rw [mul_comm (q - 1) (p - 1), Int.units_mul_self, one_smul, neg_sub]
  jacobi {p q r x y z} hx hy hz := by
    have hxy := gerstenhaberBracket_mem_sub_one hx hy
    have hyz := gerstenhaberBracket_mem_sub_one hy hz
    have hxz := gerstenhaberBracket_mem_sub_one hx hz
    simp only [← sub_eq_add_neg]
    rw [gerstenhaberBracket_of_mem hx hyz, gerstenhaberBracket_of_mem hxy hz,
      gerstenhaberBracket_of_mem hy hxz, gerstenhaberBracket_of_mem hy hz,
      gerstenhaberBracket_of_mem hx hy, gerstenhaberBracket_of_mem hx hz]
    simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      smul_sub, smul_smul, ← Int.negOnePow_add]
    set p' : ℤ := p - 1; set q' : ℤ := q - 1; set r' : ℤ := r - 1
    rw [show p + q - 1 - 1 = p' + q' by omega, show q + r - 1 - 1 = q' + r' by omega,
      show p + r - 1 - 1 = p' + r' by omega,
      npow_eq (p' * (q' + r') + q' * r') (p' * q' + p' * r' + q' * r') 0 (by ring),
      npow_eq (p' * (q' + r')) (p' * q' + p' * r') 0 (by ring),
      npow_eq ((p' + q') * r') (p' * r' + q' * r') 0 (by ring),
      npow_eq ((p' + q') * r' + p' * q') (p' * q' + p' * r' + q' * r') 0 (by ring),
      npow_eq (p' * q' + q' * (p' + r')) (q' * r') (p' * q') (by ring),
      npow_eq (p' * q' + (q' * (p' + r') + p' * r')) (p' * r' + q' * r') (p' * q') (by ring)]
    have hX := sub_eq_zero.mpr (gerstenhaberCircle_preLie hx hy hz)
    have hY : (p' * q').negOnePow • (gerstenhaberTotalCircle (gerstenhaberTotalCircle y x) z -
        gerstenhaberTotalCircle y (gerstenhaberTotalCircle x z) -
        (p' * r').negOnePow • (gerstenhaberTotalCircle (gerstenhaberTotalCircle y z) x -
          gerstenhaberTotalCircle y (gerstenhaberTotalCircle z x))) = 0 := by
      rw [sub_eq_zero.mpr (gerstenhaberCircle_preLie hy hx hz), smul_zero]
    have hZ : (p' * r' + q' * r').negOnePow •
        (gerstenhaberTotalCircle (gerstenhaberTotalCircle z x) y -
        gerstenhaberTotalCircle z (gerstenhaberTotalCircle x y) -
        (p' * q').negOnePow • (gerstenhaberTotalCircle (gerstenhaberTotalCircle z y) x -
          gerstenhaberTotalCircle z (gerstenhaberTotalCircle y x))) = 0 := by
      rw [sub_eq_zero.mpr (gerstenhaberCircle_preLie hz hx hy), smul_zero]
    simp only [smul_sub, smul_smul, ← Int.negOnePow_add] at hX hY hZ
    rw [npow_eq (p' * r' + q' * r' + p' * q') (p' * q' + p' * r' + q' * r') 0 (by ring)] at hZ
    exact preLie_jacobi_comb _ _ _ _ _ _ _ _ _ _ _ _ hX hY hZ

section BracketLemmas
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Binary self-bracket formula: `[μ, μ]_G = (2 : R) • (μ ∘ μ)` in arity `3`. -/
theorem gerstenhaberBracket_lof_two_self (μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V) :
    gerstenhaberBracket R V (DirectSum.lof R ℕ _ 2 μ) (DirectSum.lof R ℕ _ 2 μ) =
      (2 : R) • DirectSum.lof R ℕ _ 3 (gerstenhaberCircle μ μ) := by
  rw [gerstenhaberBracket_lof, gerstenhaberTotalCircle_lof (m := 2) (n := 2)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  change cochainLof R V 3 (gerstenhaberCircle μ μ) -
      (1 : ℤ).negOnePow • cochainLof R V 3 (gerstenhaberCircle μ μ) = _
  rw [Int.negOnePow_one, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul R]

/-- Characteristic-free nilpotency `d_μ (d_μ x) = 0` for any associative binary map `μ`. -/
theorem gerstenhaberBracket_lof_two_sq_zero
    {μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V}
    (hμ : gerstenhaberCircle μ μ = 0) (x : GerstenhaberCochain R V) :
    gerstenhaberBracket R V (DirectSum.lof R ℕ _ 2 μ)
      (gerstenhaberBracket R V (DirectSum.lof R ℕ _ 2 μ) x) = 0 := by
  let M := cochainLof R V 2 μ
  have hM : M ∈ gerstenhaberGrading R V 2 := lof_mem_gerstenhaberGrading 2 μ
  have hMM : gerstenhaberTotalCircle M M = 0 := by
    change gerstenhaberTotalCircle (DirectSum.lof R ℕ _ 2 μ) (DirectSum.lof R ℕ _ 2 μ) = 0
    rw [gerstenhaberTotalCircle_lof]; simp [hμ]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | of m f =>
    rw [← DirectSum.lof_eq_of R ℕ]
    let X := cochainLof R V m f
    have hX : X ∈ gerstenhaberGrading R V (m : ℤ) := lof_mem_gerstenhaberGrading m f
    have hdX : gerstenhaberBracket R V M X ∈ gerstenhaberGrading R V ((m : ℤ) + 1) := by
      simpa [show (2 : ℤ) + (m : ℤ) - 1 = (m : ℤ) + 1 by omega] using
        gerstenhaberBracket_mem_sub_one hM hX
    change gerstenhaberBracket R V M (gerstenhaberBracket R V M X) = 0
    rw [gerstenhaberBracket_of_mem hM hdX, gerstenhaberBracket_of_mem hM hX]
    set m' : ℤ := (m : ℤ) - 1
    rw [show ((2 : ℤ) - 1) * ((m : ℤ) - 1) = m' by omega,
      show ((2 : ℤ) - 1) * ((m : ℤ) + 1 - 1) = m' + 1 by omega,
      Int.negOnePow_succ, Units.neg_smul, sub_neg_eq_add]
    have hodd := gerstenhaberTotalCircle_self_right_of_odd (n := 2) ⟨0, by omega⟩ X hM
    simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      smul_sub, TauCeti.negOnePow_smul_negOnePow_smul, hodd, hMM, _root_.map_zero, sub_zero]
    have hpre := gerstenhaberCircle_preLie hM hX hM
    rw [show ((m : ℤ) - 1) * ((2 : ℤ) - 1) = m' by omega, hMM, _root_.map_zero,
      LinearMap.zero_apply, zero_sub, smul_neg] at hpre
    have hmid : m'.negOnePow • (gerstenhaberTotalCircle (gerstenhaberTotalCircle M X) M -
        gerstenhaberTotalCircle M (gerstenhaberTotalCircle X M)) =
        m'.negOnePow •
          (-(m'.negOnePow • gerstenhaberTotalCircle M (gerstenhaberTotalCircle M X))) :=
      congrArg (m'.negOnePow • ·) hpre
    rw [_root_.smul_sub, _root_.smul_neg, TauCeti.negOnePow_smul_negOnePow_smul] at hmid
    calc gerstenhaberTotalCircle M (gerstenhaberTotalCircle M X) -
          m'.negOnePow • gerstenhaberTotalCircle M (gerstenhaberTotalCircle X M) +
          m'.negOnePow • gerstenhaberTotalCircle (gerstenhaberTotalCircle M X) M
        = gerstenhaberTotalCircle M (gerstenhaberTotalCircle M X) +
          (m'.negOnePow • gerstenhaberTotalCircle (gerstenhaberTotalCircle M X) M -
            m'.negOnePow • gerstenhaberTotalCircle M (gerstenhaberTotalCircle X M)) := by abel
      _ = 0 := by rw [hmid, add_neg_cancel]

/-- Any associative binary multilinear map `μ` (`gerstenhaberCircle μ μ = 0`) induces a
characteristic-free degree-`(-1)` DG Lie algebra structure on `GerstenhaberCochain R V`. -/
theorem isDGLieAlgebra_gerstenhaberBracket_of_assoc
    {μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ V) V}
    (hμ : gerstenhaberCircle μ μ = 0) :
    TauCeti.IsDGLieAlgebra (gerstenhaberGrading R V) (-1) (gerstenhaberBracket R V)
      (gerstenhaberBracket R V (DirectSum.lof R ℕ _ 2 μ)) where
  __ := isGradedLieAlgebra_gerstenhaberBracket R V
  map_mem {p x} hx := by
    simpa [show (2 : ℤ) + p - 1 = p + 1 by omega] using
      gerstenhaberBracket_mem_sub_one (lof_mem_gerstenhaberGrading 2 μ) hx
  sq_zero := gerstenhaberBracket_lof_two_sq_zero hμ
  leibniz {p x} hx y := by
    simpa using (isGradedLieAlgebra_gerstenhaberBracket R V).jacobi_of_decomposition
      (lof_mem_gerstenhaberGrading 2 μ) hx y

end BracketLemmas

/-- For any associative `R`-algebra `A`, `mkPiAlgebraFin R 2 A` has zero self-circle. -/
@[simp, grind =]
theorem gerstenhaberCircle_mkPiAlgebraFin_two (R : Type u) (A : Type v)
    [CommRing R] [Ring A] [Algebra R A] :
    gerstenhaberCircle (MultilinearMap.mkPiAlgebraFin R 2 A)
      (MultilinearMap.mkPiAlgebraFin R 2 A) = 0 := by
  rw [gerstenhaberCircle_self_eq_zero_iff]
  intro x y z; simp [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, mul_assoc]

/-- The Hochschild cochain complex of any associative `R`-algebra `A` is a degree-`(-1)` DG Lie
algebra under `gerstenhaberBracket R A` and `[mkPiAlgebraFin R 2 A, -]_G`. -/
theorem isDGLieAlgebra_gerstenhaberBracket_mkPiAlgebraFin (R : Type u) (A : Type v)
    [CommRing R] [Ring A] [Algebra R A] :
    TauCeti.IsDGLieAlgebra (gerstenhaberGrading R A) (-1) (gerstenhaberBracket R A)
      (gerstenhaberBracket R A (DirectSum.lof R ℕ _ 2 (MultilinearMap.mkPiAlgebraFin R 2 A))) :=
  isDGLieAlgebra_gerstenhaberBracket_of_assoc (gerstenhaberCircle_mkPiAlgebraFin_two R A)

/-- Nontrivial associative witness on `Matrix (Fin 2) (Fin 2) R`. -/
theorem witness_gerstenhaberCircle_matrix_assoc (R : Type u) [CommRing R] [Nontrivial R] :
    let μ := MultilinearMap.mkPiAlgebraFin R 2 (Matrix (Fin 2) (Fin 2) R)
    μ ≠ 0 ∧ gerstenhaberCircle μ μ = 0 ∧
      TauCeti.IsDGLieAlgebra (gerstenhaberGrading R (Matrix (Fin 2) (Fin 2) R)) (-1)
        (gerstenhaberBracket R (Matrix (Fin 2) (Fin 2) R))
        (gerstenhaberBracket R (Matrix (Fin 2) (Fin 2) R) (DirectSum.lof R ℕ _ 2 μ)) := by
  refine ⟨fun h0 ↦ ?_, gerstenhaberCircle_mkPiAlgebraFin_two R _,
    isDGLieAlgebra_gerstenhaberBracket_mkPiAlgebraFin R _⟩
  have h1 : MultilinearMap.mkPiAlgebraFin R 2 (Matrix (Fin 2) (Fin 2) R) ![1, 1] = 0 := by
    simp [h0]
  simp [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ] at h1

/-- Nontrivial non-associative witness on `R × R` with `gerstenhaberCircle μ μ ≠ 0`. -/
theorem witness_gerstenhaberCircle_prod_nonassoc (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ R × R) (R × R),
      gerstenhaberCircle μ μ ≠ 0 := by
  let μ : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ R × R) (R × R) :=
    MultilinearMap.mk' (fun v ↦ ((v 0).1 * (v 1).2, (v 0).2 * (v 1).1))
      (fun v i x y ↦ by fin_cases i <;> ext <;> simp [add_mul, mul_add])
      (fun v i c x ↦ by fin_cases i <;> ext <;> simp [mul_assoc, mul_comm])
  refine ⟨μ, fun h0 ↦ ?_⟩
  have hv : gerstenhaberCircle μ μ ![(1, 0), (0, 1), (0, 1)] = 0 := by simp [h0]
  rw [gerstenhaberCircle_two_self_apply] at hv
  have hfst := congrArg Prod.fst hv; simp [μ] at hfst

end MultilinearMap

namespace DifferentialGraded

section VoronovDerived
variable {R : Type u} {L : Type v} {A : Type w}
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup A] [Module R A]

/-- **Voronov's bracket-intertwining identity** on homogeneous elements:
`D (ι (derivedBr x y)) = bracket (D (ι x)) (D (ι y))`. -/
theorem map_voronovDerived_eq_bracket
    {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L} {D : L →ₗ[R] L}
    (hD : TauCeti.IsDGLieAlgebra ℒ (-1) bracket D) {𝔄 : ℤ → Submodule R A} {ι : A →ₗ[R] L}
    (hι_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝔄 p → ι x ∈ ℒ p) {derivedBr : A →ₗ[R] A →ₗ[R] A}
    (hbr : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝔄 p → y ∈ 𝔄 q →
      derivedBr x y ∈ 𝔄 (p + q) ∧
        ι (derivedBr x y) = (p.negOnePow : ℤˣ) • bracket (D (ι x)) (ι y))
    {p q : ℤ} {x y : A} (hx : x ∈ 𝔄 p) (hy : y ∈ 𝔄 q) :
    D (ι (derivedBr x y)) = bracket (D (ι x)) (D (ι y)) := by
  rw [(hbr hx hy).2, LinearMap.map_smul_of_tower, hD.leibniz (hD.map_mem (hι_mem hx)) (ι y),
    hD.sq_zero (ι x), map_zero, LinearMap.zero_apply, zero_add, show p + 1 + -1 = p by omega,
    TauCeti.negOnePow_smul_negOnePow_smul]

/-- **Voronov's abelian derived bracket theorem (graded Lie algebra)**: lifting
`(-1)^p • bracket (D (ι x)) (ι y)` along an injective degree-`0` map `ι` with abelian image in a
degree-`(-1)` DG Lie algebra yields a degree-`0` graded Lie algebra. -/
theorem isGradedLieAlgebra_voronovDerived
    {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L} {D : L →ₗ[R] L}
    (hD : TauCeti.IsDGLieAlgebra ℒ (-1) bracket D) {𝔄 : ℤ → Submodule R A} {ι : A →ₗ[R] L}
    (hι_inj : Function.Injective ι) (hι_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝔄 p → ι x ∈ ℒ p)
    (hι_abel : ∀ x y : A, bracket (ι x) (ι y) = 0) {derivedBr : A →ₗ[R] A →ₗ[R] A}
    (hbr : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝔄 p → y ∈ 𝔄 q →
      derivedBr x y ∈ 𝔄 (p + q) ∧
        ι (derivedBr x y) = (p.negOnePow : ℤˣ) • bracket (D (ι x)) (ι y)) :
    TauCeti.IsGradedLieAlgebra 𝔄 0 derivedBr where
  bracket_mem {p q x y} hx hy := by simpa only [add_zero] using (hbr hx hy).1
  skew {p q x y} hx hy := by
    apply hι_inj
    simp only [add_zero, map_neg, LinearMap.map_smul_of_tower, (hbr hy hx).2, (hbr hx hy).2,
      smul_smul, ← Int.negOnePow_add]
    have hleib := hD.leibniz (hι_mem hx) (ι y); rw [hι_abel x y, map_zero] at hleib
    have hskew := hD.skew (hι_mem hx) (hD.map_mem (hι_mem hy))
    rw [show q + 1 + -1 = q by omega] at hskew
    have hswap : bracket (ι x) (D (ι y)) =
        -(((p + -1) * q).negOnePow • bracket (D (ι y)) (ι x)) := by
      rw [hskew, smul_neg, TauCeti.negOnePow_smul_negOnePow_smul, neg_neg]
    have hDxy : bracket (D (ι x)) (ι y) =
        ((p + -1) + (p + -1) * q).negOnePow • bracket (D (ι y)) (ι x) := by
      rw [hswap, smul_neg, smul_smul, ← Int.negOnePow_add] at hleib
      exact (eq_neg_of_add_eq_zero_left hleib.symm).trans (neg_neg _)
    rw [hDxy, smul_smul, ← Int.negOnePow_add, ← Units.neg_smul, ← Int.negOnePow_succ]
    refine congrArg (· • bracket (D (ι y)) (ι x)) ?_
    rw [Int.negOnePow_eq_iff]; exact ⟨q - p * q - p, by ring⟩
  jacobi {p q r x y z} hx hy hz := by
    apply hι_inj; simp only [add_zero, map_add, LinearMap.map_smul_of_tower]
    rw [(hbr hx (hbr hy hz).1).2, (hbr (hbr hx hy).1 hz).2, (hbr hy (hbr hx hz).1).2,
      map_voronovDerived_eq_bracket hD hι_mem hbr hx hy, (hbr hy hz).2, (hbr hx hz).2]
    simp only [LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add]
    have hjac := hD.jacobi (hD.map_mem (hι_mem hx)) (hD.map_mem (hι_mem hy)) (hι_mem hz)
    rw [show p + 1 + -1 = p by omega, show q + 1 + -1 = q by omega] at hjac
    have hsign : (p + q + p * q).negOnePow = (p * q + (q + p)).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
    rw [hjac, smul_add, smul_smul, ← Int.negOnePow_add, hsign]

/-- **Voronov's abelian derived bracket theorem (DG Lie algebra)**: if `d : A →ₗ[R] A` lifts to a
degree-`(-1)` DG Lie differential `δ` anticommuting with `D` on `range ι`, then
`(A, 𝔄, derivedBr, d)` is a degree-`0` DG Lie algebra. -/
theorem isDGLieAlgebra_voronovDerived
    {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L} {D δ : L →ₗ[R] L}
    (hD : TauCeti.IsDGLieAlgebra ℒ (-1) bracket D) (hδ : TauCeti.IsDGLieAlgebra ℒ (-1) bracket δ)
    {𝔄 : ℤ → Submodule R A} [DirectSum.Decomposition 𝔄] {ι : A →ₗ[R] L}
    (hι_inj : Function.Injective ι) (hι_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝔄 p → ι x ∈ ℒ p)
    (hι_abel : ∀ x y : A, bracket (ι x) (ι y) = 0) {derivedBr : A →ₗ[R] A →ₗ[R] A}
    (hbr : ∀ ⦃p q : ℤ⦄ ⦃x y : A⦄, x ∈ 𝔄 p → y ∈ 𝔄 q →
      derivedBr x y ∈ 𝔄 (p + q) ∧
        ι (derivedBr x y) = (p.negOnePow : ℤˣ) • bracket (D (ι x)) (ι y))
    {d : A →ₗ[R] A} (hd_mem : ∀ ⦃p : ℤ⦄ ⦃x : A⦄, x ∈ 𝔄 p → d x ∈ 𝔄 (p + 1))
    (hι_d : ∀ x : A, ι (d x) = δ (ι x)) (hDδ : ∀ x : A, D (δ (ι x)) + δ (D (ι x)) = 0) :
    TauCeti.IsDGLieAlgebra 𝔄 0 derivedBr d where
  __ := isGradedLieAlgebra_voronovDerived hD hι_inj hι_mem hι_abel hbr
  map_mem := hd_mem
  sq_zero x := hι_inj (by rw [hι_d, hι_d, hδ.sq_zero, map_zero])
  leibniz {p x} hx y := by
    induction y using DirectSum.Decomposition.inductionOn 𝔄 with
    | zero => simp
    | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
    | @homogeneous q y =>
      obtain ⟨y, hy⟩ := y; apply hι_inj
      simp only [add_zero, map_add, LinearMap.map_smul_of_tower]
      rw [hι_d, (hbr hx hy).2, (hbr (hd_mem hx) hy).2, (hbr hx (hd_mem hy)).2, hι_d, hι_d]
      simp only [LinearMap.map_smul_of_tower, smul_smul]
      rw [hδ.leibniz (hD.map_mem (hι_mem hx)) (ι y), smul_add, smul_smul,
        show p + 1 + -1 = p by omega, Int.units_mul_self, one_smul,
        eq_neg_of_add_eq_zero_left (hDδ x), map_neg, LinearMap.neg_apply, Int.negOnePow_succ,
        Units.neg_smul, smul_neg, neg_neg]

end VoronovDerived

/-- Nontrivial Voronov witness: embedding `Matrix (Fin 2) (Fin 2) R` as `0`-cochains inside
`GerstenhaberCochain R (Matrix (Fin 2) (Fin 2) R)` recovers the nonzero matrix commutator. -/
theorem witness_isGradedLieAlgebra_voronovDerived (R : Type u) [CommRing R] [Nontrivial R] :
    let M := Matrix (Fin 2) (Fin 2) R
    ∃ (ι : M →ₗ[R] MultilinearMap.GerstenhaberCochain R M) (derivedBr : M →ₗ[R] M →ₗ[R] M),
      Function.Injective ι ∧
      (∀ x y : M, MultilinearMap.gerstenhaberBracket R M (ι x) (ι y) = 0) ∧
      derivedBr ≠ 0 ∧ TauCeti.IsGradedLieAlgebra (TauCeti.trivialGrading R M) 0 derivedBr := by
  let M := Matrix (Fin 2) (Fin 2) R
  let c0 : M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ M) M :=
    { toFun := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ M)
      map_add' := fun a b ↦ by ext v; simp
      map_smul' := fun r a ↦ by ext v; simp }
  let ι : M →ₗ[R] MultilinearMap.GerstenhaberCochain R M := DirectSum.lof R ℕ _ 0 ∘ₗ c0
  let μ := MultilinearMap.mkPiAlgebraFin R 2 M
  let D := MultilinearMap.gerstenhaberBracket R M (DirectSum.lof R ℕ _ 2 μ)
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    have h0 : (ι a) 0 = (ι b) 0 := DFunLike.congr_fun hab 0
    simpa [ι, c0] using DFunLike.congr_fun h0 Fin.elim0
  have hι_mem : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ TauCeti.trivialGrading R M p →
      ι x ∈ MultilinearMap.gerstenhaberGrading R M p := fun p x hx ↦ by
    rcases (TauCeti.mem_trivialGrading_iff R M).mp hx with rfl | ⟨_, rfl⟩
    · exact MultilinearMap.lof_mem_gerstenhaberGrading 0 (c0 x)
    · simp
  have hι_abel : ∀ x y : M, MultilinearMap.gerstenhaberBracket R M (ι x) (ι y) = 0 :=
    fun x y ↦ by simp [ι]
  let derivedBr : M →ₗ[R] M →ₗ[R] M := TauCeti.gradedCommutator (TauCeti.trivialGrading R M)
  have hbr : ∀ ⦃p q : ℤ⦄ ⦃x y : M⦄, x ∈ TauCeti.trivialGrading R M p →
      y ∈ TauCeti.trivialGrading R M q → derivedBr x y ∈ TauCeti.trivialGrading R M (p + q) ∧
        ι (derivedBr x y) =
          (p.negOnePow : ℤˣ) • MultilinearMap.gerstenhaberBracket R M (D (ι x)) (ι y) := by
    intro p q x y hx hy
    rcases (TauCeti.mem_trivialGrading_iff R M).mp hx with rfl | ⟨_, rfl⟩; swap; · simp
    rcases (TauCeti.mem_trivialGrading_iff R M).mp hy with rfl | ⟨_, rfl⟩; swap; · simp
    refine ⟨(TauCeti.mem_trivialGrading_iff R M).mpr (Or.inl rfl), ?_⟩
    simp only [derivedBr, TauCeti.gradedCommutator_trivialGrading, Int.negOnePow_zero, one_smul,
      ι, D, LinearMap.comp_apply, MultilinearMap.gerstenhaberBracket_lof,
      MultilinearMap.gerstenhaberTotalCircle_lof_zero_left, smul_zero, sub_zero,
      MultilinearMap.gerstenhaberTotalCircle_lof_succ_left]
    have hF (w : Fin 1 → M) :
        MultilinearMap.gerstenhaberCircleSucc μ (c0 x) w = x * w 0 - w 0 * x := by
      rw [MultilinearMap.gerstenhaberCircleSucc_apply, Fin.sum_univ_two,
        MultilinearMap.compNth_zero_apply, MultilinearMap.compNth_one_apply]
      change (0 : ℤ).negOnePow • μ ![c0 x _, w 0] + (-1 : ℤ).negOnePow • μ ![w 0, c0 x _] = _
      rw [Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, one_smul, Units.neg_smul,
        one_smul, ← sub_eq_add_neg]
      simp [c0, μ, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]
    congr 1; refine MultilinearMap.ext fun v ↦ ?_
    rw [MultilinearMap.gerstenhaberCircleSucc_apply, Fin.sum_univ_one,
      MultilinearMap.compNth_apply, hF]
    simp [c0]
  refine ⟨ι, derivedBr, hι_inj, hι_abel, fun h0 ↦ ?_, isGradedLieAlgebra_voronovDerived
    (MultilinearMap.isDGLieAlgebra_gerstenhaberBracket_mkPiAlgebraFin R M)
    hι_inj hι_mem hι_abel hbr⟩
  let e01 : M := Matrix.single (0 : Fin 2) 1 1; let e10 : M := Matrix.single (1 : Fin 2) 0 1
  have hev : derivedBr e01 e10 = 0 := by simp [h0]
  rw [show derivedBr e01 e10 = e01 * e10 - e10 * e01 from
    TauCeti.gradedCommutator_trivialGrading e01 e10] at hev
  dsimp only [e01, e10] at hev
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at hev
  have h00 : ((Matrix.single 0 0 1 - Matrix.single 1 1 1 :
      Matrix (Fin 2) (Fin 2) R) 0 0) = 0 := by rw [hev]; rfl
  simp at h00

end DifferentialGraded

end
