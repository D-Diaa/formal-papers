/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorBeurling.Basic

/-!
# Modular Fourier Splitting on Hardy Space

Develops the $m$-fold modular Fourier splitting unitary equivalence
`HardySpace.modSplitEquiv` identifying `HardySpace` with
`PiLp 2 (fun _ : Fin m ↦ HardySpace)` for every `m ≥ 1`, decomposing each Hardy function
$f \in H^2(\mathbb{T})$ along residue classes modulo $m$ via
$\widehat{(M_m f)_j}(k) = \widehat{f}(m k + j)$.

## Main declarations

- `HardySpace.modSplitEquiv`, `HardySpace.modSplitEquiv_def`,
  `HardySpace.hardyBasis_repr_modSplitEquiv`, `HardySpace.hardyBasis_repr_modSplitEquiv_symm`,
  `HardySpace.modSplitEquiv_hardyBasis`, `HardySpace.modSplitEquiv_symm_single_hardyBasis`,
  `HardySpace.modSplitEquiv_symm_single`: the $m$-fold modular Fourier splitting unitary
  equivalence and its coordinate/basis API.
- `HardySpace.modSplitEquiv_hardyShift_pow`, `HardySpace.modSplitEquiv_hardyBackwardShift_pow`,
  `HardySpace.modSplitEquiv_hardyShift_pow_mul`, `HardySpace.modSplitEquiv_symm_piLpShift_pow`,
  `HardySpace.modSplitEquiv_hardyBackwardShift_pow_mul`,
  `HardySpace.modSplitEquiv_toeplitz_natCast`: intertwining of $S^m$, $(S^m)^*$, and $T_{e_m}$
  with `HardySpace.piLpShift m` and its adjoint.
- `HardySpace.mem_ker_hardyBackwardShift_pow_iff`,
  `HardySpace.mem_ker_hardyBackwardShift_pow_iff_forall_ge`,
  `HardySpace.finrank_ker_hardyBackwardShift_pow`: Fourier-coefficient kernel characterization
  and dimension of `ker (hardyBackwardShift ^ m)`.
- `HardySpace.diskFunction_eq_modSplitEquiv`, `HardySpace.diskFunction_modSplitEquiv_symm`: the
  holomorphic disc-function identity $F_f(z) = \sum_{j=0}^{m-1} z^j F_{(M_m f)_j}(z^m)$.
- `HardySpace.modSplitEquiv_two_eq_paritySplitEquiv`, `HardySpace.modSplitEquiv_one`:
  specializations to $m = 2$ (`HardySpace.paritySplitEquiv`) and $m = 1$
  (`HardySpace.piLpFinOneEquiv`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HardySpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

/-! ### Section 1: Euclidean Division Equivalence and Modular Splitting -/

section ModSplit

private def natProdFinEquiv (m : ℕ) [NeZero m] : ℕ × Fin m ≃ ℕ where
  toFun p := m * p.1 + p.2
  invFun n := (n / m, ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩)
  left_inv p := by
    refine Prod.ext ?_ (Fin.ext ?_)
    · dsimp only
      rw [Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv n := Nat.div_add_mod n m

private lemma memℓp_modSplit (m : ℕ) [NeZero m] (f : HardySpace) (j : Fin m) :
    Memℓp (fun k : ℕ ↦ hardyBasis.repr f (m * k + j)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hf : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
  exact hf.comp_injective fun a b h ↦ Nat.mul_left_cancel (NeZero.pos m) (Nat.add_right_cancel h)

private lemma memℓp_modSplit_symm (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    Memℓp (fun n : ℕ ↦ hardyBasis.repr (g ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) (n / m)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hg : ∀ j : Fin m, Summable fun k : ℕ ↦ ‖hardyBasis.repr (g j) k‖ ^ 2 := fun j ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hardyBasis.repr (g j))).summable (by norm_num)
  have hprod : Summable fun q : Fin m × ℕ ↦ ‖hardyBasis.repr (g q.1) q.2‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hg, (hasSum_fintype _).summable⟩
  have hcomm : Summable fun p : ℕ × Fin m ↦ ‖hardyBasis.repr (g p.2) p.1‖ ^ 2 :=
    (Equiv.prodComm ℕ (Fin m)).summable_iff.mpr hprod
  exact ((natProdFinEquiv m).symm.summable_iff.mpr hcomm).congr fun n ↦ rfl

private lemma hasSum_norm_sq_hardyBasis_repr (x : HardySpace) :
    HasSum (fun n : ℕ ↦ ‖hardyBasis.repr x n‖ ^ 2) (‖x‖ ^ 2) := by
  have hre := RCLike.reCLM.hasSum (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ)
    (hardyBasis.repr x) (hardyBasis.repr x))
  simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
    Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    LinearIsometryEquiv.norm_map] using hre

/-- The $m$-fold modular Fourier splitting unitary equivalence
`HardySpace ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin m ↦ HardySpace)`, sending $f \in H^2(\mathbb{T})$ to the
tuple whose $j$-th component ($0 \le j < m$) has $k$-th Fourier coefficient
$\widehat{f}(m k + j)$. -/
@[expose]
public def modSplitEquiv (m : ℕ) [NeZero m] :
    HardySpace ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin m ↦ HardySpace) where
  toFun f := WithLp.toLp 2
    (fun j : Fin m ↦ hardyBasis.repr.symm
      ⟨fun k ↦ hardyBasis.repr f (m * k + j), by exact memℓp_modSplit m f j⟩)
  invFun g := hardyBasis.repr.symm
    ⟨fun n ↦ hardyBasis.repr (g ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) (n / m),
      by exact memℓp_modSplit_symm m g⟩
  map_add' f₁ f₂ := PiLp.ext fun j ↦ by
    apply hardyBasis.repr.injective
    ext k
    simp only [PiLp.add_apply, map_add, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add,
      Pi.add_apply]
  map_smul' c f := PiLp.ext fun j ↦ by
    apply hardyBasis.repr.injective
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, LinearIsometryEquiv.apply_symm_apply,
      lp.coeFn_smul, Pi.smul_apply]
  left_inv f := by
    apply hardyBasis.repr.injective
    ext n
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (hardyBasis.repr f) (Nat.div_add_mod n m)
  right_inv g := PiLp.ext fun j ↦ by
    apply hardyBasis.repr.injective
    ext k
    simp only [LinearIsometryEquiv.apply_symm_apply]
    have hinv := (natProdFinEquiv m).left_inv (k, j)
    have hk : (m * k + j) / m = k := congrArg Prod.fst hinv
    have hj : (⟨(m * k + j) % m, Nat.mod_lt (m * k + j) (NeZero.pos m)⟩ : Fin m) = j :=
      congrArg Prod.snd hinv
    rw [hj, hk]
  norm_map' f := by
    let p : Fin m → HardySpace := fun j ↦
      hardyBasis.repr.symm ⟨fun k ↦ hardyBasis.repr f (m * k + j), memℓp_modSplit m f j⟩
    have hf : HasSum (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) (‖f‖ ^ 2) :=
      hasSum_norm_sq_hardyBasis_repr f
    have hcomm :
        HasSum (fun q : Fin m × ℕ ↦ ‖hardyBasis.repr f (m * q.2 + q.1)‖ ^ 2) (‖f‖ ^ 2) :=
      (Equiv.prodComm (Fin m) ℕ).hasSum_iff.mpr ((natProdFinEquiv m).hasSum_iff.mpr hf)
    have hp : ∀ j : Fin m,
        HasSum (fun k : ℕ ↦ ‖hardyBasis.repr f (m * k + j)‖ ^ 2) (‖p j‖ ^ 2) := fun j ↦ by
      simpa only [p, LinearIsometryEquiv.apply_symm_apply] using
        hasSum_norm_sq_hardyBasis_repr (p j)
    have hfin : HasSum (fun j : Fin m ↦ ‖p j‖ ^ 2) (‖f‖ ^ 2) := hcomm.prod_fiberwise hp
    have hsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact (hasSum_fintype _).unique hfin
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Fourier coordinates of the $j$-th component of `HardySpace.modSplitEquiv m f`. -/
@[simp, grind =]
public theorem hardyBasis_repr_modSplitEquiv (m : ℕ) [NeZero m] (f : HardySpace)
    (j : Fin m) (k : ℕ) :
    hardyBasis.repr (modSplitEquiv m f j) k = hardyBasis.repr f (m * k + j) := by
  simp [modSplitEquiv]

/-- Fourier-coordinate characterization of `HardySpace.modSplitEquiv`: `modSplitEquiv m f = g`
iff every component `g j` has $k$-th Fourier coefficient `hardyBasis.repr f (m * k + j)`. -/
public theorem modSplitEquiv_def (m : ℕ) [NeZero m] (f : HardySpace)
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    modSplitEquiv m f = g ↔
      ∀ (j : Fin m) (k : ℕ), hardyBasis.repr (g j) k = hardyBasis.repr f (m * k + j) := by
  constructor
  · rintro rfl j k
    exact hardyBasis_repr_modSplitEquiv m f j k
  · intro h
    refine PiLp.ext fun j ↦ hardyBasis.repr.injective <| lp.ext <| funext fun k ↦ ?_
    rw [hardyBasis_repr_modSplitEquiv, h j k]

/-- Fourier-coordinate characterization of `(HardySpace.modSplitEquiv m).symm`. -/
public theorem modSplitEquiv_symm_def (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) (f : HardySpace) :
    (modSplitEquiv m).symm g = f ↔
      ∀ n : ℕ, hardyBasis.repr f n =
        hardyBasis.repr (g ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) (n / m) := by
  rw [LinearIsometryEquiv.symm_apply_eq, eq_comm, modSplitEquiv_def]
  constructor
  · intro h n
    have hnk := h ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ (n / m)
    dsimp only at hnk
    rw [Nat.div_add_mod] at hnk
    exact hnk.symm
  · intro h j k
    have hmk := h (m * k + j)
    have hinv := (natProdFinEquiv m).left_inv (k, j)
    have hk : (m * k + j) / m = k := congrArg Prod.fst hinv
    have hj : (⟨(m * k + j) % m, Nat.mod_lt (m * k + j) (NeZero.pos m)⟩ : Fin m) = j :=
      congrArg Prod.snd hinv
    rw [hj, hk] at hmk
    exact hmk.symm

/-- Fourier coordinates of `(HardySpace.modSplitEquiv m).symm g`. -/
@[simp, grind =]
public theorem hardyBasis_repr_modSplitEquiv_symm (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) (n : ℕ) :
    hardyBasis.repr ((modSplitEquiv m).symm g) n =
      hardyBasis.repr (g ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩) (n / m) := by
  have h := hardyBasis_repr_modSplitEquiv m ((modSplitEquiv m).symm g)
    ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ (n / m)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  dsimp only at h
  rw [Nat.div_add_mod] at h
  exact h.symm

/-- Action of `HardySpace.modSplitEquiv m` on the Hardy Hilbert basis `hardyBasis`. -/
@[simp]
public theorem modSplitEquiv_hardyBasis (m : ℕ) [NeZero m] (n : ℕ) :
    modSplitEquiv m (hardyBasis n) =
      PiLp.single 2 ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ (hardyBasis (n / m)) := by
  refine PiLp.ext fun j ↦ hardyBasis.repr.injective <| lp.ext <| funext fun k ↦ ?_
  rw [hardyBasis_repr_modSplitEquiv, HilbertBasis.repr_self, lp.single_apply]
  by_cases hj : j = ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩
  · subst hj
    rw [PiLp.single_eq_same, HilbertBasis.repr_self, lp.single_apply]
    by_cases hk : k = n / m
    · subst hk
      rw [Nat.div_add_mod, Pi.single_eq_same, Pi.single_eq_same]
    · have hne : m * k + n % m ≠ n := by
        intro heq
        apply hk
        have := congrArg (fun x ↦ x / m) heq
        rwa [Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt (Nat.mod_lt n (NeZero.pos m)),
          add_zero] at this
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
  · rw [PiLp.single_eq_of_ne 2 hj, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hne : m * k + j ≠ n := by
      intro heq
      apply hj
      ext
      have := congrArg (fun x ↦ x % m) heq
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
    rw [Pi.single_eq_of_ne hne]

/-- Action of `HardySpace.modSplitEquiv m` on `hardyBasis (m * k + j)`. -/
public theorem modSplitEquiv_hardyBasis_mul_add (m : ℕ) [NeZero m] (k : ℕ) (j : Fin m) :
    modSplitEquiv m (hardyBasis (m * k + j)) = PiLp.single 2 j (hardyBasis k) := by
  have hinv := (natProdFinEquiv m).left_inv (k, j)
  have hk : (m * k + j) / m = k := congrArg Prod.fst hinv
  have hj : (⟨(m * k + j) % m, Nat.mod_lt (m * k + j) (NeZero.pos m)⟩ : Fin m) = j :=
    congrArg Prod.snd hinv
  rw [modSplitEquiv_hardyBasis, hj, hk]

/-- Inverse modular splitting maps `PiLp.single 2 j (hardyBasis k)` to `hardyBasis (m * k + j)`. -/
@[simp]
public theorem modSplitEquiv_symm_single_hardyBasis (m : ℕ) [NeZero m] (j : Fin m) (k : ℕ) :
    (modSplitEquiv m).symm (PiLp.single 2 j (hardyBasis k)) = hardyBasis (m * k + j) := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_hardyBasis_mul_add]

/-! ### Section 2: Intertwining Shifts and Toeplitz Powers -/

section ShiftIntertwining

/-- Fourier coordinates of `(hardyShift ^ d) f` for any `d : ℕ`. -/
public theorem hardyBasis_repr_hardyShift_pow (d : ℕ) (f : HardySpace) (n : ℕ) :
    hardyBasis.repr ((hardyShift ^ d) f) n = if n < d then 0 else hardyBasis.repr f (n - d) := by
  rw [hardyShift_pow, hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
  by_cases hn : n < d
  · rw [ite_eq_left hn, HardySpace.fourierCoeff_eq_zero f (by omega)]
  · rw [ite_eq_right hn, show (n : ℤ) - (d : ℕ) = ((n - d : ℕ) : ℤ) by omega, ← hardyBasis_repr]

/-- Fourier coordinates of `(hardyBackwardShift ^ d) f` for any `d : ℕ`. -/
public theorem hardyBasis_repr_hardyBackwardShift_pow (d : ℕ) (f : HardySpace) (n : ℕ) :
    hardyBasis.repr ((hardyBackwardShift ^ d) f) n = hardyBasis.repr f (n + d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift, ih, add_assoc,
      add_comm 1 d]

/-- Inverse modular splitting sends `PiLp.single 2 j f` to the $j$-th forward shift of the $0$-th
embedding of `f`. -/
public theorem modSplitEquiv_symm_single (m : ℕ) [NeZero m] (j : Fin m) (f : HardySpace) :
    (modSplitEquiv m).symm (PiLp.single 2 j f) =
      (hardyShift ^ (j : ℕ)) ((modSplitEquiv m).symm (PiLp.single 2 0 f)) := by
  refine hardyBasis.repr.injective <| lp.ext <| funext fun n ↦ ?_
  rw [hardyBasis_repr_modSplitEquiv_symm, hardyBasis_repr_hardyShift_pow]
  by_cases hn : n < (j : ℕ)
  · rw [ite_eq_left hn]
    have hne : (⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ : Fin m) ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (lt_trans hn j.isLt)] at hval
      omega
    simp [hne]
  · rw [ite_eq_right hn, hardyBasis_repr_modSplitEquiv_symm]
    have hmod_iff : (n - (j : ℕ)) % m = 0 ↔ n % m = (j : ℕ) := by
      have hdecomp : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      constructor
      · intro h0
        have hq : n - (j : ℕ) = m * ((n - (j : ℕ)) / m) := by
          have := Nat.div_add_mod (n - (j : ℕ)) m
          omega
        have hn_eq : n = m * ((n - (j : ℕ)) / m) + (j : ℕ) := by omega
        have := congrArg (fun x ↦ x % m) hn_eq
        rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
      · intro hnj
        have hnj_sub : n - (j : ℕ) = m * (n / m) := by omega
        rw [hnj_sub, Nat.mul_mod_right]
    by_cases hnj : n % m = (j : ℕ)
    · have hj_eq : (⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ : Fin m) = j := Fin.ext hnj
      have h0_eq :
          (⟨(n - (j : ℕ)) % m, Nat.mod_lt (n - (j : ℕ)) (NeZero.pos m)⟩ : Fin m) = 0 :=
        Fin.ext (hmod_iff.mpr hnj)
      have hq : (n - (j : ℕ)) / m = n / m := by
        have hsub : n - (j : ℕ) = m * (n / m) := by
          have := Nat.div_add_mod n m
          omega
        rw [hsub, Nat.mul_div_right _ (NeZero.pos m)]
      rw [hj_eq, h0_eq, PiLp.single_eq_same, PiLp.single_eq_same, hq]
    · have hj_ne : (⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ : Fin m) ≠ j := by
        intro heq; exact hnj (congrArg Fin.val heq)
      have h0_ne :
          (⟨(n - (j : ℕ)) % m, Nat.mod_lt (n - (j : ℕ)) (NeZero.pos m)⟩ : Fin m) ≠ 0 := by
        intro heq
        exact hnj (hmod_iff.mp (congrArg Fin.val heq))
      simp [hj_ne, h0_ne]

/-- `modSplitEquiv m` intertwines `hardyShift ^ m` with `piLpShift m`. -/
@[simp]
public theorem modSplitEquiv_hardyShift_pow (m : ℕ) [NeZero m] (f : HardySpace) :
    modSplitEquiv m ((hardyShift ^ m) f) = piLpShift m (modSplitEquiv m f) := by
  rw [modSplitEquiv_def]
  intro j k
  rw [piLpShift_apply, hardyBasis_repr_hardyShift_pow]
  cases k with
  | zero =>
    have hlt : m * 0 + (j : ℕ) < m := by simp
    rw [ite_eq_left hlt, hardyShift_def]
    change hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (modSplitEquiv m f j)) 0 = 0
    rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub]
    exact HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  | succ k =>
    have hge : ¬(m * (k + 1) + (j : ℕ) < m) := by
      rw [mul_add, mul_one]
      omega
    rw [ite_eq_right hge, hardyShift_def]
    change hardyBasis.repr (toeplitz (fourierLp (T := 1) ∞ 1) (modSplitEquiv m f j)) (k + 1) = _
    rw [hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ← hardyBasis_repr,
      hardyBasis_repr_modSplitEquiv]
    exact congrArg (hardyBasis.repr f) (by rw [mul_add, mul_one]; omega)

/-- `modSplitEquiv m` intertwines `hardyBackwardShift ^ m` with `(piLpShift m)†`. -/
@[simp]
public theorem modSplitEquiv_hardyBackwardShift_pow (m : ℕ) [NeZero m] (f : HardySpace) :
    modSplitEquiv m ((hardyBackwardShift ^ m) f) =
      ContinuousLinearMap.adjoint (piLpShift m) (modSplitEquiv m f) := by
  rw [modSplitEquiv_def]
  intro j k
  rw [adjoint_piLpShift_apply, hardyBasis_repr_hardyBackwardShift, hardyBasis_repr_modSplitEquiv,
    hardyBasis_repr_hardyBackwardShift_pow]
  exact congrArg (hardyBasis.repr f) (by ring)

/-- `modSplitEquiv m` intertwines `hardyShift ^ (k * m)` with `(piLpShift m) ^ k`. -/
@[simp]
public theorem modSplitEquiv_hardyShift_pow_mul (m k : ℕ) [NeZero m] (f : HardySpace) :
    modSplitEquiv m ((hardyShift ^ (k * m)) f) = (piLpShift m ^ k) (modSplitEquiv m f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * m) m, pow_add, mul_apply_eq_comp,
      modSplitEquiv_hardyShift_pow, ih, pow_succ', mul_apply_eq_comp]

/-- `(modSplitEquiv m).symm` intertwines `piLpShift m` with `hardyShift ^ m`. -/
@[simp]
public theorem modSplitEquiv_symm_piLpShift (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    (modSplitEquiv m).symm (piLpShift m g) = (hardyShift ^ m) ((modSplitEquiv m).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_hardyShift_pow,
    LinearIsometryEquiv.apply_symm_apply]

/-- `(modSplitEquiv m).symm` intertwines `(piLpShift m) ^ k` with `hardyShift ^ (k * m)`. -/
@[simp]
public theorem modSplitEquiv_symm_piLpShift_pow (m k : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    (modSplitEquiv m).symm ((piLpShift m ^ k) g) =
      (hardyShift ^ (k * m)) ((modSplitEquiv m).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_hardyShift_pow_mul,
    LinearIsometryEquiv.apply_symm_apply]

/-- `modSplitEquiv m` intertwines `hardyBackwardShift ^ (k * m)` with `((piLpShift m)†) ^ k`. -/
@[simp]
public theorem modSplitEquiv_hardyBackwardShift_pow_mul (m k : ℕ) [NeZero m] (f : HardySpace) :
    modSplitEquiv m ((hardyBackwardShift ^ (k * m)) f) =
      (ContinuousLinearMap.adjoint (piLpShift m) ^ k) (modSplitEquiv m f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * m) m, pow_add, mul_apply_eq_comp,
      modSplitEquiv_hardyBackwardShift_pow, ih, pow_succ', mul_apply_eq_comp]

/-- `(modSplitEquiv m).symm` intertwines `(piLpShift m)†` with `hardyBackwardShift ^ m`. -/
@[simp]
public theorem modSplitEquiv_symm_adjoint_piLpShift (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    (modSplitEquiv m).symm (ContinuousLinearMap.adjoint (piLpShift m) g) =
      (hardyBackwardShift ^ m) ((modSplitEquiv m).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_hardyBackwardShift_pow,
    LinearIsometryEquiv.apply_symm_apply]

/-- `(modSplitEquiv m).symm` intertwines `((piLpShift m)†) ^ k` with
`hardyBackwardShift ^ (k * m)`. -/
@[simp]
public theorem modSplitEquiv_symm_adjoint_piLpShift_pow (m k : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    (modSplitEquiv m).symm ((ContinuousLinearMap.adjoint (piLpShift m) ^ k) g) =
      (hardyBackwardShift ^ (k * m)) ((modSplitEquiv m).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_hardyBackwardShift_pow_mul,
    LinearIsometryEquiv.apply_symm_apply]

/-- `modSplitEquiv m` intertwines `toeplitz (fourierLp ∞ m)` with `piLpShift m`. -/
@[simp]
public theorem modSplitEquiv_toeplitz_natCast (m : ℕ) [NeZero m] (f : HardySpace) :
    modSplitEquiv m (toeplitz (fourierLp (T := 1) ∞ (m : ℤ)) f) =
      piLpShift m (modSplitEquiv m f) := by
  rw [toeplitz_fourierLp_natCast, ← hardyShift_def, modSplitEquiv_hardyShift_pow]

/-- `modSplitEquiv m` identifies `ker (hardyBackwardShift ^ m)` with `ker (piLpShift m)†`. -/
public theorem mem_ker_hardyBackwardShift_pow_iff (m : ℕ) [NeZero m] (f : HardySpace) :
    f ∈ LinearMap.ker (hardyBackwardShift ^ m).toLinearMap ↔
      modSplitEquiv m f ∈
        LinearMap.ker (ContinuousLinearMap.adjoint (piLpShift m)).toLinearMap := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← modSplitEquiv_hardyBackwardShift_pow]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  exact (modSplitEquiv m).injective (h.trans (map_zero _).symm)

/-- A function `f : HardySpace` lies in `ker (hardyBackwardShift ^ d)` iff all of its Fourier
coefficients of index `n ≥ d` vanish. -/
public theorem mem_ker_hardyBackwardShift_pow_iff_forall_ge (d : ℕ) (f : HardySpace) :
    f ∈ LinearMap.ker (hardyBackwardShift ^ d).toLinearMap ↔
      ∀ n : ℕ, d ≤ n → hardyBasis.repr f n = 0 := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hf n hn
    have h0 := congrArg (fun x : HardySpace ↦ hardyBasis.repr x (n - d)) hf
    rw [hardyBasis_repr_hardyBackwardShift_pow, map_zero, lp.coeFn_zero, Pi.zero_apply,
      Nat.sub_add_cancel hn] at h0
    exact h0
  · intro h
    refine hardyBasis.repr.injective <| lp.ext <| funext fun n ↦ ?_
    rw [hardyBasis_repr_hardyBackwardShift_pow, map_zero, lp.coeFn_zero, Pi.zero_apply]
    exact h (n + d) (Nat.le_add_left d n)

/-- The complex dimension of `ker (hardyBackwardShift ^ m)` equals `m` for every `m ≥ 1`. -/
public theorem finrank_ker_hardyBackwardShift_pow (m : ℕ) [NeZero m] :
    Module.finrank ℂ (LinearMap.ker (hardyBackwardShift ^ m).toLinearMap) = m := by
  let e : ↥(LinearMap.ker (hardyBackwardShift ^ m).toLinearMap) ≃ₗ[ℂ]
      ↥(LinearMap.ker (ContinuousLinearMap.adjoint (piLpShift m)).toLinearMap) :=
    { toFun := fun x ↦ ⟨modSplitEquiv m x.1, (mem_ker_hardyBackwardShift_pow_iff m x.1).mp x.2⟩
      invFun := fun y ↦ ⟨(modSplitEquiv m).symm y.1,
        (mem_ker_hardyBackwardShift_pow_iff m ((modSplitEquiv m).symm y.1)).mpr (by simp)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun _ ↦ Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _) }
  rw [e.finrank_eq, finrank_ker_adjoint_piLpShift]

end ShiftIntertwining

/-! ### Section 3: Disk-Function Decomposition and Specializations (`m = 1, 2`) -/

section DiskFunctionAndSpecializations

/-- Disk-function $m$-fold modular decomposition
$F_f(z) = \sum_{j=0}^{m-1} z^j F_{(M_m f)_j}(z^m)$ for `‖z‖ < 1`. -/
public theorem diskFunction_eq_modSplitEquiv (m : ℕ) [NeZero m] (f : HardySpace) {z : ℂ}
    (hz : ‖z‖ < 1) :
    f.diskFunction z =
      ∑ j : Fin m, z ^ (j : ℕ) * (modSplitEquiv m f j).diskFunction (z ^ m) := by
  have hzm : ‖z ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (NeZero.ne m)
  have hf : HasSum (fun n : ℕ ↦ fourierCoeff (f : L2T) n * z ^ n) (f.diskFunction z) :=
    f.hasSum_diskFunction hz
  have hcomm :
      HasSum (fun q : Fin m × ℕ ↦ fourierCoeff (f : L2T) (m * q.2 + q.1) * z ^ (m * q.2 + q.1))
        (f.diskFunction z) :=
    (Equiv.prodComm (Fin m) ℕ).hasSum_iff.mpr ((natProdFinEquiv m).hasSum_iff.mpr hf)
  have hj : ∀ j : Fin m,
      HasSum (fun k : ℕ ↦ fourierCoeff (f : L2T) (m * k + j) * z ^ (m * k + j))
        (z ^ (j : ℕ) * (modSplitEquiv m f j).diskFunction (z ^ m)) := fun j ↦ by
    refine (((modSplitEquiv m f j).hasSum_diskFunction hzm).mul_left (z ^ (j : ℕ))).congr_fun
      fun k ↦ ?_
    rw [← hardyBasis_repr, hardyBasis_repr_modSplitEquiv, hardyBasis_repr, pow_add, pow_mul,
      Nat.cast_add, Nat.cast_mul]
    ring
  have hfin : HasSum (fun j : Fin m ↦ z ^ (j : ℕ) * (modSplitEquiv m f j).diskFunction (z ^ m))
      (f.diskFunction z) :=
    hcomm.prod_fiberwise hj
  exact hfin.unique (hasSum_fintype _)

/-- Disk-function formula for `(modSplitEquiv m).symm g` on the open unit disc `‖z‖ < 1`. -/
public theorem diskFunction_modSplitEquiv_symm (m : ℕ) [NeZero m]
    (g : PiLp 2 (fun _ : Fin m ↦ HardySpace)) {z : ℂ} (hz : ‖z‖ < 1) :
    ((modSplitEquiv m).symm g).diskFunction z =
      ∑ j : Fin m, z ^ (j : ℕ) * (g j).diskFunction (z ^ m) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    diskFunction_eq_modSplitEquiv m ((modSplitEquiv m).symm g) hz

/-- Disk-function formula for `(modSplitEquiv m).symm (PiLp.single 2 j f)` on `‖z‖ < 1`. -/
public theorem diskFunction_modSplitEquiv_symm_single (m : ℕ) [NeZero m] (j : Fin m)
    (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    ((modSplitEquiv m).symm (PiLp.single 2 j f)).diskFunction z =
      z ^ (j : ℕ) * f.diskFunction (z ^ m) := by
  rw [diskFunction_modSplitEquiv_symm m (PiLp.single 2 j f) hz,
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    PiLp.single_eq_same]

/-- At `m = 2`, `HardySpace.modSplitEquiv 2` coincides with `HardySpace.paritySplitEquiv`. -/
public theorem modSplitEquiv_two_eq_paritySplitEquiv (f : HardySpace) :
    modSplitEquiv 2 f = paritySplitEquiv f := by
  rw [modSplitEquiv_def]
  intro j k
  fin_cases j
  · simp
  · simp

/-- At `m = 2`, `(HardySpace.modSplitEquiv 2).symm` coincides with
`HardySpace.paritySplitEquiv.symm`. -/
public theorem modSplitEquiv_two_symm_eq_paritySplitEquiv_symm
    (g : PiLp 2 (fun _ : Fin 2 ↦ HardySpace)) :
    (modSplitEquiv 2).symm g = paritySplitEquiv.symm g := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_two_eq_paritySplitEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- At `m = 1`, composing `HardySpace.modSplitEquiv 1` with `HardySpace.piLpFinOneEquiv` gives the
identity on `HardySpace`. -/
public theorem modSplitEquiv_one (f : HardySpace) :
    piLpFinOneEquiv (modSplitEquiv 1 f) = f := by
  refine hardyBasis.repr.injective <| lp.ext <| funext fun k ↦ ?_
  rw [piLpFinOneEquiv_apply, hardyBasis_repr_modSplitEquiv]
  simp

/-- At `m = 1`, `HardySpace.modSplitEquiv 1` agrees with `HardySpace.piLpFinOneEquiv.symm`. -/
public theorem modSplitEquiv_one_eq_symm (f : HardySpace) :
    modSplitEquiv 1 f = piLpFinOneEquiv.symm f := by
  rw [LinearIsometryEquiv.eq_symm_apply]
  exact modSplitEquiv_one f

/-- At `m = 1`, `(HardySpace.modSplitEquiv 1).symm` agrees with `HardySpace.piLpFinOneEquiv`. -/
public theorem modSplitEquiv_one_symm (g : PiLp 2 (fun _ : Fin 1 ↦ HardySpace)) :
    (modSplitEquiv 1).symm g = piLpFinOneEquiv g := by
  rw [LinearIsometryEquiv.symm_apply_eq, modSplitEquiv_one_eq_symm,
    LinearIsometryEquiv.symm_apply_apply]

end DiskFunctionAndSpecializations

end ModSplit

end HardySpace
