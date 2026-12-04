module

public import PaperLib.NumberTheory.IwasawaTheory.KatoZeta.SchollMotiveWeight
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Eichler–Shimura Hecke Polynomials, Odd Conjugation, and Hodge Periods

Algebraic and linear-algebraic structure of the $2$-dimensional eigenform realization cut out inside
A. J. Scholl's Kuga–Sato Chow motive (*Invent. Math.* 100 (1990), §§1–4), covering Eichler–Shimura
Hecke characteristic polynomials, odd complex-conjugation eigenspace decompositions, critical-strip
Hodge filtration transversality, and Kato's $\pm$-period isomorphisms (*Astérisque* 295 (2004), §2,
§§4.9–4.10):

1. **Eichler–Shimura Hecke polynomials and Newton recurrences**: defines `heckeEulerPoly`,
   `heckeCharPoly`, and `heckePowerSum`, and proves `charpoly_eq_heckeCharPoly`,
   `frob_cayley_hamilton`, `det_one_sub_smul_frob`, `trace_frob_pow_add_two`, and
   `trace_frob_pow_eq_heckePowerSum` on any $2$-dimensional $E$-vector space.
2. **Odd complex conjugation and critical-strip Hodge transversality**: characterizes
   `IsOddModularInvolution` via $\det(c) = -1 \iff \mathrm{tr}(c) = 0 \iff \dim_E V^\pm = 1$,
   establishes step properties of `modularHodgeFil`, and proves
   `critical_strip_hodge_transversality` and period isomorphisms `hodgeToPlusEquiv`,
   `hodgeToMinusEquiv` across $1 \le j \le k - 1$.
3. **Even-involution sharpness and Ramanujan $\Delta$ witness**: proves vanishing of one
   $\pm$-eigenspace when $\det(c) = +1$ (`even_involution_eigenspace_vanishes`,
   `not_isCompl_both_eigenspaces_of_det_one`) and instantiates all hypotheses on Ramanujan's
   weight-$12$ $\Delta$-form at $p = 2$ over $\mathbb{Q}$ (`ramanujanDeltaAtTwo_witness`).

## Main declarations

* `NumberTheory.IwasawaTheory.KatoZeta.heckeEulerPoly`,
  `NumberTheory.IwasawaTheory.KatoZeta.heckeCharPoly`,
  `NumberTheory.IwasawaTheory.KatoZeta.heckePowerSum`,
  `NumberTheory.IwasawaTheory.KatoZeta.frob_cayley_hamilton`,
  `NumberTheory.IwasawaTheory.KatoZeta.det_one_sub_smul_frob`,
  `NumberTheory.IwasawaTheory.KatoZeta.trace_frob_pow_eq_heckePowerSum`.
* `NumberTheory.IwasawaTheory.KatoZeta.IsOddModularInvolution`,
  `NumberTheory.IwasawaTheory.KatoZeta.plusEigenspace`,
  `NumberTheory.IwasawaTheory.KatoZeta.minusEigenspace`,
  `NumberTheory.IwasawaTheory.KatoZeta.modularHodgeFil`,
  `NumberTheory.IwasawaTheory.KatoZeta.critical_strip_hodge_transversality`,
  `NumberTheory.IwasawaTheory.KatoZeta.hodgeToPlusEquiv`,
  `NumberTheory.IwasawaTheory.KatoZeta.hodgeToMinusEquiv`.
* `NumberTheory.IwasawaTheory.KatoZeta.even_involution_eigenspace_vanishes`,
  `NumberTheory.IwasawaTheory.KatoZeta.not_isCompl_both_eigenspaces_of_det_one`,
  `NumberTheory.IwasawaTheory.KatoZeta.ramanujanDeltaAtTwo_witness`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

/-! ### 1. Eichler–Shimura Hecke Polynomials and Newton Recurrences -/

section HeckePolynomials

/-- Eichler–Shimura Hecke Euler polynomial $1 - a_p X + \varepsilon(p) p^{k-1} X^2 \in E[X]$. -/
noncomputable def heckeEulerPoly {E : Type*} [CommRing E] (a_p eps_p : E) (p k : ℕ) :
    Polynomial E :=
  1 - Polynomial.C a_p * Polynomial.X + Polynomial.C (eps_p * (p : E) ^ (k - 1)) * Polynomial.X ^ 2

/-- Reciprocal Frobenius characteristic polynomial $X^2 - a_p X + \varepsilon(p) p^{k-1}$. -/
noncomputable def heckeCharPoly {E : Type*} [CommRing E] (a_p eps_p : E) (p k : ℕ) :
    Polynomial E :=
  Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C (eps_p * (p : E) ^ (k - 1))

/-- Recursive Newton power-sum sequence $(s_n)_{n \ge 0}$ associated with $P_{\mathrm{char}}(X)$. -/
def heckePowerSum {E : Type*} [CommRing E] (a_p eps_p : E) (p k : ℕ) : ℕ → E
  | 0 => 2
  | 1 => a_p
  | n + 2 =>
      a_p * heckePowerSum a_p eps_p p k (n + 1) -
        eps_p * (p : E) ^ (k - 1) * heckePowerSum a_p eps_p p k n

@[simp]
theorem heckePowerSum_zero {E : Type*} [CommRing E] (a_p eps_p : E) (p k : ℕ) :
    heckePowerSum a_p eps_p p k 0 = 2 := rfl

@[simp]
theorem heckePowerSum_one {E : Type*} [CommRing E] (a_p eps_p : E) (p k : ℕ) :
    heckePowerSum a_p eps_p p k 1 = a_p := rfl

@[simp]
theorem heckePowerSum_add_two {E : Type*} [CommRing E] (a_p eps_p : E) (p k n : ℕ) :
    heckePowerSum a_p eps_p p k (n + 2) =
      a_p * heckePowerSum a_p eps_p p k (n + 1) -
        eps_p * (p : E) ^ (k - 1) * heckePowerSum a_p eps_p p k n := rfl

section Frobenius2D

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- On any $2$-dimensional $E$-vector space $V$, `Frob` with trace $a_p$ and determinant
$\varepsilon(p) p^{k-1}$ has characteristic polynomial `heckeCharPoly a_p eps_p p k`. -/
theorem charpoly_eq_heckeCharPoly (hdim : Module.finrank E V = 2) (Frob : V →ₗ[E] V)
    (a_p eps_p : E) (p k : ℕ) (htr : LinearMap.trace E V Frob = a_p)
    (hdet : LinearMap.det Frob = eps_p * (p : E) ^ (k - 1)) :
    Frob.charpoly = heckeCharPoly a_p eps_p p k := by
  let b : Module.Basis (Fin 2) E V := Module.finBasisOfFinrankEq E V hdim
  rw [← LinearMap.charpoly_toMatrix Frob b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace E b Frob, LinearMap.det_toMatrix b Frob, htr, hdet]
  rfl

/-- Two-dimensional Eichler–Shimura–Deligne Cayley–Hamilton identity. -/
theorem frob_cayley_hamilton (hdim : Module.finrank E V = 2) (Frob : V →ₗ[E] V)
    (a_p eps_p : E) (p k : ℕ) (htr : LinearMap.trace E V Frob = a_p)
    (hdet : LinearMap.det Frob = eps_p * (p : E) ^ (k - 1)) :
    Frob ^ 2 - a_p • Frob + (eps_p * (p : E) ^ (k - 1)) • (1 : V →ₗ[E] V) = 0 := by
  have hch := LinearMap.aeval_self_charpoly Frob
  rw [charpoly_eq_heckeCharPoly hdim Frob a_p eps_p p k htr hdet] at hch
  unfold heckeCharPoly at hch
  simpa [map_add, map_sub, map_pow, Polynomial.aeval_C, Algebra.smul_def] using hch

/-- Euler-factor determinant identity $\det(\mathrm{id}_V - t\,\mathrm{Frob}) =
P_{\mathrm{Euler}}(t)$. -/
theorem det_one_sub_smul_frob (hdim : Module.finrank E V = 2) (Frob : V →ₗ[E] V)
    (a_p eps_p : E) (p k : ℕ) (htr : LinearMap.trace E V Frob = a_p)
    (hdet : LinearMap.det Frob = eps_p * (p : E) ^ (k - 1)) (t : E) :
    LinearMap.det (LinearMap.id - t • Frob) = (heckeEulerPoly a_p eps_p p k).eval t := by
  let b : Module.Basis (Fin 2) E V := Module.finBasisOfFinrankEq E V hdim
  let M : Matrix (Fin 2) (Fin 2) E := LinearMap.toMatrix b b Frob
  have hdet_lhs : LinearMap.det (LinearMap.id - t • Frob) = (1 - t • M).det := by
    rw [← LinearMap.det_toMatrix b (LinearMap.id - t • Frob)]
    simp [M, map_sub, map_smul]
  have htrM : M.trace = a_p := by rw [← LinearMap.trace_eq_matrix_trace E b Frob, htr]
  have hdetM : M.det = eps_p * (p : E) ^ (k - 1) := by rw [LinearMap.det_toMatrix b Frob, hdet]
  unfold heckeEulerPoly
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  rw [hdet_lhs, ← htrM, ← hdetM, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte]
  ring

/-- Two-step Newton trace recurrence for Frobenius powers $\mathrm{Frob}^n$ ($n \ge 0$). -/
theorem trace_frob_pow_add_two (hdim : Module.finrank E V = 2) (Frob : V →ₗ[E] V)
    (a_p eps_p : E) (p k n : ℕ) (htr : LinearMap.trace E V Frob = a_p)
    (hdet : LinearMap.det Frob = eps_p * (p : E) ^ (k - 1)) :
    LinearMap.trace E V (Frob ^ (n + 2)) =
      a_p * LinearMap.trace E V (Frob ^ (n + 1)) -
        eps_p * (p : E) ^ (k - 1) * LinearMap.trace E V (Frob ^ n) := by
  have hmul : (Frob ^ 2 - a_p • Frob + (eps_p * (p : E) ^ (k - 1)) • (1 : V →ₗ[E] V)) *
      Frob ^ n = 0 := by rw [frob_cayley_hamilton hdim Frob a_p eps_p p k htr hdet, zero_mul]
  rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_add,
    show 2 + n = n + 2 by omega, show Frob * Frob ^ n = Frob ^ (n + 1) by rw [← pow_succ']] at hmul
  have htr_zero := congrArg (LinearMap.trace E V) hmul
  simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul] at htr_zero
  exact eq_of_sub_eq_zero (by linear_combination htr_zero)

/-- Closed-form identification $\mathrm{tr}(\mathrm{Frob}^n) = s_n$ for all $n \ge 0$. -/
theorem trace_frob_pow_eq_heckePowerSum (hdim : Module.finrank E V = 2) (Frob : V →ₗ[E] V)
    (a_p eps_p : E) (p k : ℕ) (htr : LinearMap.trace E V Frob = a_p)
    (hdet : LinearMap.det Frob = eps_p * (p : E) ^ (k - 1)) :
    ∀ n : ℕ, LinearMap.trace E V (Frob ^ n) = heckePowerSum a_p eps_p p k n
  | 0 => by
    rw [pow_zero, heckePowerSum_zero]
    change LinearMap.trace E V LinearMap.id = 2
    rw [LinearMap.trace_id, hdim]
    norm_num
  | 1 => by rw [pow_one, heckePowerSum_one, htr]
  | n + 2 => by
    rw [trace_frob_pow_add_two hdim Frob a_p eps_p p k n htr hdet,
      trace_frob_pow_eq_heckePowerSum hdim Frob a_p eps_p p k htr hdet (n + 1),
      trace_frob_pow_eq_heckePowerSum hdim Frob a_p eps_p p k htr hdet n, heckePowerSum_add_two]

end Frobenius2D

end HeckePolynomials

/-! ### 2. Odd Complex Conjugation and Critical-Strip Hodge Transversality -/

section OddInvolutionAndHodge

/-- Plus-eigenspace projector $\frac{1}{2}(\mathrm{id}_V + c)$. -/
noncomputable def plusProj {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) : V →ₗ[E] V := (2 : E)⁻¹ • (LinearMap.id + c)

/-- Minus-eigenspace projector $\frac{1}{2}(\mathrm{id}_V - c)$. -/
noncomputable def minusProj {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) : V →ₗ[E] V := (2 : E)⁻¹ • (LinearMap.id - c)

/-- Plus-eigenspace $V^+ = \ker(c - \mathrm{id}_V)$. -/
def plusEigenspace {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) : Submodule E V := LinearMap.ker (c - LinearMap.id)

/-- Minus-eigenspace $V^- = \ker(c + \mathrm{id}_V)$. -/
def minusEigenspace {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) : Submodule E V := LinearMap.ker (c + LinearMap.id)

private lemma mem_plusEigenspace_iff {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) (v : V) : v ∈ plusEigenspace c ↔ c v = v := by
  rw [plusEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

private lemma mem_minusEigenspace_iff {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) (v : V) : v ∈ minusEigenspace c ↔ c v = -v := by
  rw [minusEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Predicate that $c : V \to_L V$ is an odd modular involution
($\dim_E V = 2$, $c^2 = \mathrm{id}_V$, $\det(c) = -1$). -/
def IsOddModularInvolution {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (c : V →ₗ[E] V) : Prop :=
  Module.finrank E V = 2 ∧ c ∘ₗ c = LinearMap.id ∧ LinearMap.det c = -1

/-- Weight-$k$ modular Hodge filtration $\{\mathrm{Fil}^j V\}_{j \ge 0}$ attached to $L \le V$. -/
def modularHodgeFil {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (k : ℕ) (L : Submodule E V) (j : ℕ) : Submodule E V :=
  if j = 0 then ⊤ else if j < k then L else ⊥

@[simp]
theorem modularHodgeFil_zero {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (k : ℕ) (L : Submodule E V) : modularHodgeFil k L 0 = ⊤ := rfl

/-- Step properties of the weight-$k$ modular Hodge filtration for $k \ge 2$ and $\dim_E L = 1$. -/
theorem modularHodgeFil_steps {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (hdim : Module.finrank E V = 2) {k : ℕ} (hk : 2 ≤ k)
    {L : Submodule E V} (hL : Module.finrank E L = 1) :
    Antitone (modularHodgeFil k L) ∧ modularHodgeFil k L 0 = ⊤ ∧ modularHodgeFil k L k = ⊥ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        ⊥ < modularHodgeFil k L j ∧ modularHodgeFil k L j < ⊤ ∧
          Module.finrank E (modularHodgeFil k L j) = 1 := by
  refine ⟨fun i j hij ↦ ?_, rfl, ?_, fun j hj1 hjk ↦ ?_⟩
  · unfold modularHodgeFil
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, le_top]
    · simp only [hi, show j ≠ 0 by omega, ↓reduceIte]
      by_cases hjk : j < k
      · simp only [hjk, show i < k by omega, ↓reduceIte, le_rfl]
      · simp only [hjk, ↓reduceIte, bot_le]
  · unfold modularHodgeFil
    simp [show k ≠ 0 by omega]
  · have hfil : modularHodgeFil k L j = L := by
      unfold modularHodgeFil
      simp [show j ≠ 0 by omega, show j < k by omega]
    rw [hfil]
    refine ⟨bot_lt_iff_ne_bot.mpr fun hb ↦ ?_, lt_top_iff_ne_top.mpr fun ht ↦ ?_, hL⟩
    · rw [hb, finrank_bot] at hL
      omega
    · rw [ht, finrank_top, hdim] at hL
      omega

section OddInvolution

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- Image of `plusProj c` lies in `plusEigenspace c` whenever $c^2 = \mathrm{id}_V$. -/
theorem plusProj_mem_plusEigenspace {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) (v : V) :
    plusProj c v ∈ plusEigenspace c := by
  have hc2 : c (c v) = v := LinearMap.congr_fun hc v
  rw [mem_plusEigenspace_iff, plusProj, LinearMap.smul_apply, map_smul, LinearMap.add_apply,
    map_add, LinearMap.id_apply, hc2, add_comm]

/-- Image of `minusProj c` lies in `minusEigenspace c` whenever $c^2 = \mathrm{id}_V$. -/
theorem minusProj_mem_minusEigenspace {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) (v : V) :
    minusProj c v ∈ minusEigenspace c := by
  have hc2 : c (c v) = v := LinearMap.congr_fun hc v
  rw [mem_minusEigenspace_iff, minusProj, LinearMap.smul_apply, map_smul, LinearMap.sub_apply,
    map_sub, LinearMap.id_apply, hc2, ← smul_neg, neg_sub]

section CharZeroInvolution

variable [CharZero E]

/-- Decomposition $v = \pi_+(c)(v) + \pi_-(c)(v)$ in characteristic $0$. -/
theorem plusProj_add_minusProj (c : V →ₗ[E] V) (v : V) :
    plusProj c v + minusProj c v = v := by
  rw [plusProj, minusProj, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, ← smul_add, add_add_sub_cancel, ← two_smul E v,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- For any involution $c^2 = \mathrm{id}_V$ in characteristic $0$, `plusEigenspace c` and
`minusEigenspace c` are complementary subspaces (`V = V⁺ ⊕ V⁻`). -/
theorem isCompl_plusEigenspace_minusEigenspace {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) :
    IsCompl (plusEigenspace c) (minusEigenspace c) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro v ⟨hp, hm⟩
    have hp' : c v = v := (mem_plusEigenspace_iff c v).mp hp
    have hm' : c v = -v := (mem_minusEigenspace_iff c v).mp hm
    have h2 : (2 : E) • v = 0 := by
      rw [two_smul]
      nth_rw 1 [← hp']
      rw [hm', neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [← plusProj_add_minusProj c v]
    exact Submodule.add_mem_sup (plusProj_mem_plusEigenspace hc v)
      (minusProj_mem_minusEigenspace hc v)

/-- Explicit $E$-linear eigenspace decomposition
`(plusEigenspace c × minusEigenspace c) ≃ₗ[E] V`. -/
noncomputable def eigenspaceDirectSumEquiv {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) :
    (plusEigenspace c × minusEigenspace c) ≃ₗ[E] V :=
  Submodule.prodEquivOfIsCompl (plusEigenspace c) (minusEigenspace c)
    (isCompl_plusEigenspace_minusEigenspace hc)

/-- Even involution $c = \mathrm{id}_V$ on a $2$-dimensional characteristic-$0$ space has
$\det(c) = +1$, $\dim_E V^+ = 2$, and $\dim_E V^- = 0$. -/
theorem minusEigenspace_id_finrank_zero (hdim : Module.finrank E V = 2) :
    LinearMap.det (LinearMap.id : V →ₗ[E] V) = 1 ∧
      Module.finrank E (plusEigenspace (LinearMap.id : V →ₗ[E] V)) = 2 ∧
      Module.finrank E (minusEigenspace (LinearMap.id : V →ₗ[E] V)) = 0 := by
  refine ⟨LinearMap.det_id, ?_, ?_⟩
  · rw [Submodule.eq_top_iff'.mpr fun v ↦ (mem_plusEigenspace_iff _ v).mpr rfl, finrank_top, hdim]
  · have hbot : minusEigenspace (LinearMap.id : V →ₗ[E] V) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [mem_minusEigenspace_iff, LinearMap.id_apply] at hv
      have h2 : (2 : E) • v = 0 := by
        rw [two_smul]
        nth_rw 2 [hv]
        exact add_neg_cancel v
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hbot, finrank_bot]

section FiniteDim2D

variable [FiniteDimensional E V]

omit [CharZero E] in
private lemma involution_trace_smul_eq (hdim : Module.finrank E V = 2) {c : V →ₗ[E] V}
    (hc : c ∘ₗ c = LinearMap.id) :
    (LinearMap.trace E V c) • c = (1 + LinearMap.det c) • LinearMap.id := by
  have hch := frob_cayley_hamilton hdim c (LinearMap.trace E V c) (LinearMap.det c) 1 1
    rfl (by simp)
  have hc2 : c ^ 2 = LinearMap.id := by
    rw [sq]
    exact hc
  rw [hc2, show (1 : V →ₗ[E] V) = LinearMap.id from rfl] at hch
  simp only [Nat.sub_self, pow_zero, mul_one] at hch
  refine LinearMap.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun hch v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, add_smul, one_smul] at hv ⊢
  calc
    LinearMap.trace E V c • c v
      = (v + LinearMap.det c • v) - (v - LinearMap.trace E V c • c v + LinearMap.det c • v) := by
        abel
    _ = v + LinearMap.det c • v := by rw [hv, sub_zero]

/-- On a $2$-dimensional characteristic-$0$ space $V$, an involution $c^2 = \mathrm{id}_V$ has
$\det(c) = -1$ if and only if $\mathrm{tr}(c) = 0$. -/
theorem isOddModularInvolution_iff_trace_eq_zero (hdim : Module.finrank E V = 2) {c : V →ₗ[E] V}
    (hc : c ∘ₗ c = LinearMap.id) :
    IsOddModularInvolution c ↔ LinearMap.trace E V c = 0 := by
  have hrel := involution_trace_smul_eq hdim hc
  have htr_id : LinearMap.trace E V (LinearMap.id : V →ₗ[E] V) = 2 := by
    rw [LinearMap.trace_id, hdim]
    norm_num
  constructor
  · rintro ⟨_, _, hdet⟩
    rw [hdet, add_neg_cancel, zero_smul] at hrel
    have hcomp : ((LinearMap.trace E V c) • c) ∘ₗ c = 0 := by rw [hrel, LinearMap.zero_comp]
    rw [LinearMap.smul_comp, hc] at hcomp
    have htr2 := congrArg (LinearMap.trace E V) hcomp
    rw [map_smul, htr_id, map_zero, smul_eq_mul] at htr2
    exact (mul_eq_zero.mp htr2).resolve_right two_ne_zero
  · intro htr0
    refine ⟨hdim, hc, ?_⟩
    rw [htr0, zero_smul] at hrel
    have htr2 := congrArg (LinearMap.trace E V) hrel.symm
    rw [map_smul, htr_id, map_zero, smul_eq_mul] at htr2
    have hsum0 : 1 + LinearMap.det c = 0 := (mul_eq_zero.mp htr2).resolve_right two_ne_zero
    linear_combination hsum0

/-- For any odd modular involution $c$, $\dim_E V^+ = 1$. -/
theorem finrank_plusEigenspace_eq_one {c : V →ₗ[E] V} (hodd : IsOddModularInvolution c) :
    Module.finrank E (plusEigenspace c) = 1 := by
  have htr0 := (isOddModularInvolution_iff_trace_eq_zero hodd.1 hodd.2.1).mp hodd
  rcases hodd with ⟨hdim, hc, _⟩
  have hsum : Module.finrank E (plusEigenspace c) + Module.finrank E (minusEigenspace c) = 2 := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq (eigenspaceDirectSumEquiv hc), hdim]
  have hp_ne0 : Module.finrank E (plusEigenspace c) ≠ 0 := fun hp0 ↦ by
    have hm_top : minusEigenspace c = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hc_neg : c = -LinearMap.id := LinearMap.ext fun v ↦
      (mem_minusEigenspace_iff c v).mp (hm_top.symm ▸ Submodule.mem_top)
    rw [hc_neg, map_neg, LinearMap.trace_id, hdim] at htr0
    norm_num at htr0
  have hm_ne0 : Module.finrank E (minusEigenspace c) ≠ 0 := fun hm0 ↦ by
    have hp_top : plusEigenspace c = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hc_id : c = LinearMap.id := LinearMap.ext fun v ↦
      (mem_plusEigenspace_iff c v).mp (hp_top.symm ▸ Submodule.mem_top)
    rw [hc_id, LinearMap.trace_id, hdim] at htr0
    norm_num at htr0
  omega

/-- For any odd modular involution $c$, $\dim_E V^- = 1$. -/
theorem finrank_minusEigenspace_eq_one {c : V →ₗ[E] V} (hodd : IsOddModularInvolution c) :
    Module.finrank E (minusEigenspace c) = 1 := by
  have hp1 := finrank_plusEigenspace_eq_one hodd
  have hsum : Module.finrank E (plusEigenspace c) + Module.finrank E (minusEigenspace c) = 2 := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq (eigenspaceDirectSumEquiv hodd.2.1), hodd.1]
  omega

/-- Critical-strip Hodge transversality ($1 \le j \le k - 1$). -/
theorem critical_strip_hodge_transversality {c : V →ₗ[E] V} (hodd : IsOddModularInvolution c)
    {k : ℕ} {L : Submodule E V} (hL : Module.finrank E L = 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    ((modularHodgeFil k L j ⊓ plusEigenspace c = ⊥ ∧
        modularHodgeFil k L j ⊓ minusEigenspace c = ⊥) ↔
      IsCompl (modularHodgeFil k L j) ((modularHodgeFil k L j).map c)) ∧
    ((modularHodgeFil k L j ⊓ plusEigenspace c = ⊥ ∧
        modularHodgeFil k L j ⊓ minusEigenspace c = ⊥) →
      IsCompl (modularHodgeFil k L j) (plusEigenspace c) ∧
        IsCompl (modularHodgeFil k L j) (minusEigenspace c)) := by
  have hfil : modularHodgeFil k L j = L := by
    unfold modularHodgeFil
    simp [show j ≠ 0 by omega, show j < k by omega]
  rw [hfil]
  let hcEquiv : V ≃ₗ[E] V := LinearEquiv.ofInvolutive c (LinearMap.congr_fun hodd.2.1)
  have hmapL_rank : Module.finrank E (L.map c) = 1 := by
    change Module.finrank E (L.map hcEquiv.toLinearMap) = 1
    rw [LinearEquiv.finrank_map_eq hcEquiv L, hL]
  have hcompl_of_inf_bot : ∀ W : Submodule E V,
      Module.finrank E W = 1 → L ⊓ W = ⊥ → IsCompl L W := fun W hW hinf ↦ by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hinf, finrank_bot, add_zero, hL, hW] at hgrass
    exact IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq (hgrass.trans hodd.1.symm))
  refine ⟨⟨fun ⟨hLp, hLm⟩ ↦ hcompl_of_inf_bot (L.map c) hmapL_rank ?_, fun hcompl ↦ ?_⟩,
    fun ⟨hLp, hLm⟩ ↦ ⟨hcompl_of_inf_bot _ (finrank_plusEigenspace_eq_one hodd) hLp,
      hcompl_of_inf_bot _ (finrank_minusEigenspace_eq_one hodd) hLm⟩⟩
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hxL, y, hyL, rfl⟩
    have hccy : c (c y) ∈ L := (LinearMap.congr_fun hodd.2.1 y).symm ▸ hyL
    have hp0 : plusProj c (c y) = 0 := by
      have hm : plusProj c (c y) ∈ L ⊓ plusEigenspace c :=
        ⟨L.smul_mem _ (L.add_mem hxL hccy), plusProj_mem_plusEigenspace hodd.2.1 (c y)⟩
      rwa [hLp, Submodule.mem_bot] at hm
    have hm0 : minusProj c (c y) = 0 := by
      have hm : minusProj c (c y) ∈ L ⊓ minusEigenspace c :=
        ⟨L.smul_mem _ (L.sub_mem hxL hccy), minusProj_mem_minusEigenspace hodd.2.1 (c y)⟩
      rwa [hLm, Submodule.mem_bot] at hm
    rw [← plusProj_add_minusProj c (c y), hp0, hm0, add_zero]
  · constructor
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxL, hxp⟩
      have hmem : x ∈ L ⊓ L.map c := ⟨hxL, x, hxL, (mem_plusEigenspace_iff c x).mp hxp⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxL, hxm⟩
      have hcx : c (-x) = x := by rw [map_neg, (mem_minusEigenspace_iff c x).mp hxm, neg_neg]
      have hmem : x ∈ L ⊓ L.map c := ⟨hxL, -x, L.neg_mem hxL, hcx⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem

omit [CharZero E] in
/-- Linear equivalence induced by a projector `p` on equal-rank subspaces when its complementary
projector `q` has trivial intersection with the source subspace. -/
noncomputable def subspaceProjEquiv {S W Q : Submodule E V} (p q : V →ₗ[E] V)
    (hp : ∀ v, p v ∈ W) (hq : ∀ v, q v ∈ Q) (hsum : ∀ v, p v + q v = v)
    (hrank : Module.finrank E S = Module.finrank E W) (hdisj : S ⊓ Q = ⊥) : S ≃ₗ[E] W :=
  let f : S →ₗ[E] W :=
    { toFun x := ⟨p x.1, hp x.1⟩
      map_add' x y := Subtype.ext (map_add p x.1 y.1)
      map_smul' r x := Subtype.ext (map_smul p r x.1) }
  let e := LinearEquiv.ofFinrankEq S W hrank
  (LinearEquiv.ofInjectiveEndo (e.symm.toLinearMap ∘ₗ f) fun x y hxy ↦ by
    have hpx : p (x - y).1 = 0 := congrArg Subtype.val
      (show f (x - y) = 0 by rw [map_sub, e.symm.injective hxy, sub_self])
    have hs := hsum (x - y).1
    rw [hpx, zero_add] at hs
    have hmem : (x - y).1 ∈ S ⊓ Q := ⟨(x - y).2, hs ▸ hq (x - y).1⟩
    rw [hdisj] at hmem
    exact sub_eq_zero.mp (Subtype.ext hmem)) ≪≫ₗ e

/-- Kato's $+$-period isomorphism $\pi_+(c)|_{\mathrm{Fil}^j V} : \mathrm{Fil}^j V
\xrightarrow{\sim} V^+$ ($1 \le j \le k - 1$). -/
noncomputable def hodgeToPlusEquiv {c : V →ₗ[E] V} (hodd : IsOddModularInvolution c) {k : ℕ}
    {L : Submodule E V} (hL : Module.finrank E L = 1) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1)
    (hdisj : modularHodgeFil k L j ⊓ minusEigenspace c = ⊥) :
    modularHodgeFil k L j ≃ₗ[E] plusEigenspace c :=
  subspaceProjEquiv (plusProj c) (minusProj c) (plusProj_mem_plusEigenspace hodd.2.1)
    (minusProj_mem_minusEigenspace hodd.2.1) (plusProj_add_minusProj c)
    (by
      have hfil : modularHodgeFil k L j = L := by
        unfold modularHodgeFil
        simp [show j ≠ 0 by omega, show j < k by omega]
      rw [hfil, hL, finrank_plusEigenspace_eq_one hodd]) hdisj

/-- Kato's $-$-period isomorphism $\pi_-(c)|_{\mathrm{Fil}^j V} : \mathrm{Fil}^j V
\xrightarrow{\sim} V^-$ ($1 \le j \le k - 1$). -/
noncomputable def hodgeToMinusEquiv {c : V →ₗ[E] V} (hodd : IsOddModularInvolution c) {k : ℕ}
    {L : Submodule E V} (hL : Module.finrank E L = 1) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1)
    (hdisj : modularHodgeFil k L j ⊓ plusEigenspace c = ⊥) :
    modularHodgeFil k L j ≃ₗ[E] minusEigenspace c :=
  subspaceProjEquiv (minusProj c) (plusProj c) (minusProj_mem_minusEigenspace hodd.2.1)
    (plusProj_mem_plusEigenspace hodd.2.1)
    (fun v ↦ by rw [add_comm, plusProj_add_minusProj c v])
    (by
      have hfil : modularHodgeFil k L j = L := by
        unfold modularHodgeFil
        simp [show j ≠ 0 by omega, show j < k by omega]
      rw [hfil, hL, finrank_minusEigenspace_eq_one hodd]) hdisj

/-! ### 3. Even-Involution Sharpness and Ramanujan $\Delta$ Instantiation -/

/-- Even involution $c = -\mathrm{id}_V$ on a $2$-dimensional characteristic-$0$ space has
$\det(c) = +1$ and $\dim_E V^+ = 0$. -/
theorem plusEigenspace_neg_id_finrank_zero (hdim : Module.finrank E V = 2) :
    LinearMap.det (-LinearMap.id : V →ₗ[E] V) = 1 ∧
      Module.finrank E (plusEigenspace (-LinearMap.id : V →ₗ[E] V)) = 0 := by
  refine ⟨?_, ?_⟩
  · let b : Module.Basis (Fin 2) E V := Module.finBasisOfFinrankEq E V hdim
    rw [← LinearMap.det_toMatrix b (-LinearMap.id), map_neg, LinearMap.toMatrix_id,
      Matrix.det_neg, Fintype.card_fin]
    simp
  · have hbot : plusEigenspace (-LinearMap.id : V →ₗ[E] V) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [mem_plusEigenspace_iff, LinearMap.neg_apply, LinearMap.id_apply] at hv
      have h2 : (2 : E) • v = 0 := by
        rw [two_smul]
        nth_rw 1 [← hv]
        exact neg_add_cancel v
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hbot, finrank_bot]

/-- Every even involution ($c^2 = \mathrm{id}_V$, $\det(c) = +1$) on a $2$-dimensional
characteristic-$0$ space satisfies $c = \mathrm{id}_V$ ($\dim_E V^- = 0$) or $c = -\mathrm{id}_V$
($\dim_E V^+ = 0$). -/
theorem even_involution_eigenspace_vanishes (hdim : Module.finrank E V = 2)
    {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) (hdet : LinearMap.det c = 1) :
    (c = LinearMap.id ∧ Module.finrank E (minusEigenspace c) = 0) ∨
      (c = -LinearMap.id ∧ Module.finrank E (plusEigenspace c) = 0) := by
  have hrel := involution_trace_smul_eq hdim hc
  rw [hdet, show (1 : E) + 1 = 2 by ring] at hrel
  have htr_eq := congrArg (LinearMap.trace E V) hrel
  rw [map_smul, map_smul, LinearMap.trace_id, hdim, smul_eq_mul, smul_eq_mul] at htr_eq
  have hsq : (LinearMap.trace E V c - 2) * (LinearMap.trace E V c + 2) = 0 := by
    push_cast at htr_eq
    linear_combination htr_eq
  rcases mul_eq_zero.mp hsq with hpos | hneg
  · left
    rw [sub_eq_zero.mp hpos] at hrel
    have hcid : c = LinearMap.id := LinearMap.ext fun v ↦ by
      have hv := congrArg (fun w : V ↦ (2 : E)⁻¹ • w) (LinearMap.congr_fun hrel v)
      simpa [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := E))] using hv
    exact ⟨hcid, hcid ▸ (minusEigenspace_id_finrank_zero hdim).2.2⟩
  · right
    rw [eq_neg_of_add_eq_zero_left hneg] at hrel
    have hc_neg : c = -LinearMap.id := LinearMap.ext fun v ↦ by
      have hv := congrArg (fun w : V ↦ -(2 : E)⁻¹ • w) (LinearMap.congr_fun hrel v)
      simpa [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := E))] using hv
    exact ⟨hc_neg, hc_neg ▸ (plusEigenspace_neg_id_finrank_zero hdim).2⟩

/-- When $\det(c) = +1$, no $1$-dimensional subspace $L \le V$ is complementary to both $V^+$ and
$V^-$. -/
theorem not_isCompl_both_eigenspaces_of_det_one (hdim : Module.finrank E V = 2)
    {c : V →ₗ[E] V} (hc : c ∘ₗ c = LinearMap.id) (hdet : LinearMap.det c = 1)
    {L : Submodule E V} (hL : Module.finrank E L = 1) :
    ¬(IsCompl L (plusEigenspace c) ∧ IsCompl L (minusEigenspace c)) := by
  rintro ⟨hcp, hcm⟩
  have hsp := Submodule.finrank_sup_add_finrank_inf_eq L (plusEigenspace c)
  rw [hcp.sup_eq_top, hcp.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim, hL] at hsp
  have hsm := Submodule.finrank_sup_add_finrank_inf_eq L (minusEigenspace c)
  rw [hcm.sup_eq_top, hcm.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim, hL] at hsm
  rcases even_involution_eigenspace_vanishes hdim hc hdet with ⟨_, hm0⟩ | ⟨_, hp0⟩
  · omega
  · omega

end FiniteDim2D

end CharZeroInvolution

end OddInvolution

/-- Concrete Frobenius endomorphism on $\mathbb{Q}^2$ modeling Ramanujan's weight-$12$ $\Delta$-form
at $p = 2$ ($a_2 = -24$, $\varepsilon(2) = 1$, $2^{11} = 2048$). -/
def ramanujanDeltaAtTwoFrob : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin'
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (0 : ℚ)
      | 0, 1 => -2048
      | 1, 0 => 1
      | 1, 1 => -24)

/-- Unconditional concrete witness over $\mathbb{Q}$ instantiating Scholl's symmetric-power rank
$11$, non-Fontaine–Lafaille factorial breakdown at $p = 2$, the $2$-dimensional Frobenius identities
($k = 12, p = 2, a_2 = -24$), odd complex conjugation $\mathrm{diag}(1, -1)$, and critical-strip
Hodge transversality and $\pm$-period isomorphisms across $1 \le j \le 11$. -/
theorem ramanujanDeltaAtTwo_witness :
    let F := ramanujanDeltaAtTwoFrob
    let c : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      Matrix.toLin' (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
    let ω : Fin 2 → ℚ := fun _ ↦ 1
    let L : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ ({ω} : Set (Fin 2 → ℚ))
    Module.finrank ℚ (HomogSymPoly ℚ (12 - 2)) = 11 ∧
      ¬IsUnit (Nat.factorial (12 - 2) : ZMod 2) ∧
      LinearMap.trace ℚ (Fin 2 → ℚ) F = -24 ∧
      LinearMap.det F = (1 : ℚ) * (2 : ℚ) ^ (12 - 1) ∧
      IsOddModularInvolution c ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 11 →
        IsCompl (modularHodgeFil 12 L j) ((modularHodgeFil 12 L j).map c) ∧
          Nonempty (modularHodgeFil 12 L j ≃ₗ[ℚ] plusEigenspace c) ∧
          Nonempty (modularHodgeFil 12 L j ≃ₗ[ℚ] minusEigenspace c) := by
  intro F c ω L
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  have hdim : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by rw [Module.finrank_pi, Fintype.card_fin]
  have htrF : LinearMap.trace ℚ (Fin 2 → ℚ) F = -24 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b F, Matrix.trace_fin_two]
    simp [b, F, ramanujanDeltaAtTwoFrob]
  have hdetF : LinearMap.det F = (1 : ℚ) * (2 : ℚ) ^ (12 - 1) := by
    unfold F ramanujanDeltaAtTwoFrob
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num
  have hc_apply : ∀ (v : Fin 2 → ℚ) (i : Fin 2), c v i = if i = 0 then v 0 else -v 1 :=
    fun v i ↦ by
      dsimp [c, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      match i with
      | 0 => simp
      | 1 => simp
  have hc_inv : c ∘ₗ c = LinearMap.id := LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [LinearMap.comp_apply, hc_apply, hc_apply v 0, hc_apply v 1, LinearMap.id_apply]
    match i with
    | 0 => simp
    | 1 => simp
  have hdet_c : LinearMap.det c = -1 := by
    dsimp [c]
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num
  have hodd : IsOddModularInvolution c := ⟨hdim, hc_inv, hdet_c⟩
  have hω0 : ω ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℚ) = 0 := congrFun h0 0
    norm_num at h10
  have hL : Module.finrank ℚ L = 1 := finrank_span_singleton hω0
  refine ⟨finrank_modularSymWeight ℚ (by omega),
    (@not_isUnit_factorial_weight_sub_two_of_prime_le 2 12 ⟨Nat.prime_two⟩ (by omega)).2,
    htrF, hdetF, hodd, fun j hj1 hj11 ↦ ?_⟩
  have hfil : modularHodgeFil 12 L j = L := by
    unfold modularHodgeFil
    simp [show j ≠ 0 by omega, show j < 12 by omega]
  have hLp : modularHodgeFil 12 L j ⊓ plusEigenspace c = ⊥ := by
    rw [hfil, Submodule.eq_bot_iff]
    rintro x ⟨hxL, hxp⟩
    rcases Submodule.mem_span_singleton.mp hxL with ⟨a, rfl⟩
    have hcx := congrFun ((mem_plusEigenspace_iff c (a • ω)).mp hxp) 1
    rw [hc_apply] at hcx
    simp only [ω, Fin.isValue, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one] at hcx
    rw [show a = 0 by linarith, zero_smul]
  have hLm : modularHodgeFil 12 L j ⊓ minusEigenspace c = ⊥ := by
    rw [hfil, Submodule.eq_bot_iff]
    rintro x ⟨hxL, hxm⟩
    rcases Submodule.mem_span_singleton.mp hxL with ⟨a, rfl⟩
    have hcx := congrFun ((mem_minusEigenspace_iff c (a • ω)).mp hxm) 0
    rw [hc_apply] at hcx
    simp only [ω, Fin.isValue, ↓reduceIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      at hcx
    rw [show a = 0 by linarith, zero_smul]
  exact ⟨((critical_strip_hodge_transversality hodd hL hj1 hj11).1).mp ⟨hLp, hLm⟩,
    ⟨hodgeToPlusEquiv hodd hL hj1 hj11 hLm⟩, ⟨hodgeToMinusEquiv hodd hL hj1 hj11 hLp⟩⟩

/-- Diagonal odd modular involution $\mathrm{diag}(1, -1)$ on $\mathbb{Q}^2$. -/
def diagModularInvolution : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(1 : ℚ), 0], ![0, -1]])

/-- Coordinate-swap odd modular involution $(x_0, x_1) \mapsto (x_1, x_0)$ on $\mathbb{Q}^2$. -/
def swapModularInvolution : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(0 : ℚ), 1], ![1, 0]])

/-- Ground witness 1: `diagModularInvolution` satisfies `IsOddModularInvolution`. -/
theorem isOddModularInvolution_diagModularInvolution :
    IsOddModularInvolution diagModularInvolution := by
  refine ⟨by rw [Module.finrank_pi, Fintype.card_fin], ?_, ?_⟩
  · unfold diagModularInvolution
    rw [← Matrix.toLin'_mul]
    have hmul : Matrix.of ![![(1 : ℚ), 0], ![0, -1]] *
        Matrix.of ![![(1 : ℚ), 0], ![0, -1]] = 1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, Matrix.toLin'_one]
  · unfold diagModularInvolution
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num

/-- Ground witness 2: `swapModularInvolution` satisfies `IsOddModularInvolution` and differs from
`diagModularInvolution`. -/
theorem isOddModularInvolution_swapModularInvolution :
    IsOddModularInvolution swapModularInvolution ∧
      swapModularInvolution ≠ diagModularInvolution := by
  refine ⟨⟨by rw [Module.finrank_pi, Fintype.card_fin], ?_, ?_⟩, fun hEq ↦ ?_⟩
  · unfold swapModularInvolution
    rw [← Matrix.toLin'_mul]
    have hmul : Matrix.of ![![(0 : ℚ), 1], ![1, 0]] *
        Matrix.of ![![(0 : ℚ), 1], ![1, 0]] = 1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, Matrix.toLin'_one]
  · unfold swapModularInvolution
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num
  · have hval := congrFun (LinearMap.congr_fun hEq ![1, 0]) 0
    simp [swapModularInvolution, diagModularInvolution, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at hval

end OddInvolutionAndHodge

end NumberTheory.IwasawaTheory.KatoZeta

end
