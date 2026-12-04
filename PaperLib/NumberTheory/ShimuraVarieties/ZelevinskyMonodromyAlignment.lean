module

public import PaperLib.NumberTheory.ShimuraVarieties.OffprimeFrobeniusPurity
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Zelevinsky Multisegments, Ramanujan Temperedness, and Full Monodromy Alignment

This module formalizes the local representation-theoretic and Weil–Deligne side of off-prime
($w \nmid p$) local-global compatibility for regular algebraic conjugate self-dual cuspidal
automorphic representations of $\mathrm{GL}_n$ ($n \ge 2$), directly importing and applying
`PaperLib.NumberTheory.ShimuraVarieties.OffprimeFrobeniusPurity` and
`PaperLib.RepresentationTheory.Langlands.WeilDeligne`, following:

* A. Caraiani (2012), *Local-global compatibility and the action of monodromy on nearby cycles*,
  *Duke Math. J.* **161**, 2311–2413, Theorems 1.1–1.2.
* A. V. Zelevinsky (1980), *Induced representations of reductive $\mathfrak{p}$-adic groups II.
  On irreducible representations of $GL(n)$*, *Ann. Sci. École Norm. Sup.* (4) **13**, 165–210.

## Mathematical overview

1. **Zelevinsky segments, multisegment spaces, and genuine `Representation.IsWeilDeligne`.**
   A `ZelevinskySegment` stores a supercuspidal rank $r \ge 1$, segment length $s \ge 1$, real
   character-twist exponent $t \in \mathbb{R}$, and unitary Frobenius base eigenvalues
   `baseEig : Fin r → ℂˣ`. On the concrete finite-dimensional complex vector space
   `MultisegmentSpace M` attached to a `Multisegment`, geometric Frobenius acts diagonally by
   $u_{i,a} q^{(n-1)/2 + t_i + j - (s_i - 1)/2}$ while $N_{\mathrm{rec}}$ acts as the Jordan shift
   $e_{j+1} \mapsto e_j$, $e_0 \mapsto 0$. Relative to the geometric Frobenius scale character
   `frobScaleChar` ($w \mapsto q^{-w}$), we prove `(recRep q hq M).IsWeilDeligne` in
   `PaperLib.RepresentationTheory.Langlands.WeilDeligne`.
2. **Jordan kernel reconstruction, Hard Lefschetz symmetry, and Ramanujan temperedness.**
   Constructing an explicit `ℂ`-linear equivalence between $\ker(N_{\mathrm{rec}}^k)$ and functions
   on truncated segment coordinates $\{j < k\}$, we establish the exact kernel dimension formula
   $\dim_{\mathbb{C}} \ker(N_{\mathrm{rec}}^k) = \sum_i r_i \min(k, s_i)$, successive kernel
   differences $\dim \ker(N^k) - \dim \ker(N^{k-1}) = \sum_{s_i \ge k} r_i$, and the Hard
   Lefschetz isomorphism $N_{\mathrm{rec}}^k : \mathrm{Gr}_{+k}^M \xrightarrow{\sim}
   \mathrm{Gr}_{-k}^M$. Combining with `OffprimeFrobeniusPurity.frobWeight`, we prove Caraiani's
   Ramanujan temperedness theorem: monodromy-weight purity holds if and only if every segment twist
   vanishes ($t_i = 0$), forcing exact Ramanujan norm $q^{(n-1)/2}$ on unramified constituents and
   the global weight interval $[0, 2(n - 1)]$.
3. **Full Weil–Deligne monodromy alignment beyond $F$-semisimplification.**
   By descending induction peeling the maximal Frobenius weight $(n - 1) + (s_{\max} - 1)$ and its
   symmetric segment ladder from `frobEigenMultiset`, we prove that any two well-formed
   monodromy-weight pure multisegments of equal rank $n \ge 2$ with identical Frobenius
   semisimplification have identical elementary segment multisets, identical Jordan kernel
   dimensions $\dim \ker(N^k)$ for all $k \ge 0$, and an explicit
   `Representation.Equiv` satisfying `Representation.IntertwiningMap.IsWeilDeligneHom` that
   intertwines both Frobenius and the monodromy operator $N$.
4. **General-rank ground realizations ($n = 2, 3, 4$) and sharpness counterexamples.**
   Closed ground instances realize Steinberg ($n = 2$), mixed ($n = 3$), and bi-Steinberg ($n = 4$)
   parameters, while explicit rank-2 Steinberg vs split impure $\{1, 5\}$ and complementary-series
   ($t = \pm 1/4$) counterexamples prove that $F$-semisimplification alone fails to determine $N$
   without monodromy-weight purity.
-/

@[expose] public section

namespace ShimuraVariety.ZelevinskyMonodromyAlignment

/-! ### 1. Zelevinsky Segments, Multisegments, and `Representation.IsWeilDeligne` -/

/-- A single Zelevinsky segment specification $\Delta = [\pi|\det|^t]_{(s)}$, recording the rank
`cuspRank` of the underlying supercuspidal representation, the segment length `segLen`, the real
character-twist exponent `twist`, and the unitary Frobenius eigenvalues `baseEig`. -/
structure ZelevinskySegment where
  /-- Supercuspidal rank $r \ge 1$. -/
  cuspRank : ℕ
  /-- Segment length $s \ge 1$ (Jordan block size). -/
  segLen : ℕ
  /-- Real character-twist exponent $t \in \mathbb{R}$ ($t = 0$ iff tempered). -/
  twist : ℝ
  /-- Base Frobenius eigenvalues on the supercuspidal constituent. -/
  baseEig : Fin cuspRank → ℂˣ

/-- A finite multisegment decomposition of ambient rank `totalRank`, consisting of `numSegs`
indexed `ZelevinskySegment` constituents. -/
structure Multisegment where
  /-- Ambient $\mathrm{GL}_n$ rank parameter $n$ governing the central twist $(1 - n)/2$. -/
  totalRank : ℕ
  /-- Number of Zelevinsky segments in the decomposition. -/
  numSegs : ℕ
  /-- Indexed family of constituent Zelevinsky segments. -/
  seg : Fin numSegs → ZelevinskySegment

/-- Unitary non-degeneracy of a `ZelevinskySegment`: positive supercuspidal rank, positive segment
length, and unit archimedean norm `‖(baseEig a : ℂ)‖ = 1` on every supercuspidal eigenvalue. -/
def IsUnitarySegment (Δ : ZelevinskySegment) : Prop :=
  1 ≤ Δ.cuspRank ∧ 1 ≤ Δ.segLen ∧ ∀ a : Fin Δ.cuspRank, ‖(Δ.baseEig a : ℂ)‖ = 1

/-- Temperedness of a single `ZelevinskySegment` (`twist = 0`). -/
def IsTemperedSegment (Δ : ZelevinskySegment) : Prop :=
  Δ.twist = 0

/-- Total dimension $\sum_i r_i s_i$ spanned by the segments of `M`. -/
def multisegmentRankSum (M : Multisegment) : ℕ :=
  ∑ i : Fin M.numSegs, (M.seg i).cuspRank * (M.seg i).segLen

/-- Well-formedness of a `Multisegment` in general rank $n \ge 2$: ambient rank at least $2$,
exact partition identity $\sum_i r_i s_i = n$, and unitary non-degeneracy of every segment. -/
def IsWellFormedMultisegment (M : Multisegment) : Prop :=
  2 ≤ M.totalRank ∧
    multisegmentRankSum M = M.totalRank ∧
    ∀ i : Fin M.numSegs, IsUnitarySegment (M.seg i)

/-- Temperedness of a `Multisegment`: every constituent segment has vanishing real twist
`t_i = 0`. -/
def IsTemperedMultisegment (M : Multisegment) : Prop :=
  ∀ i : Fin M.numSegs, (M.seg i).twist = 0

/-- Index type of elementary rank-1 segment blocks `(i, a)` inside `M`. -/
abbrev ElemIdx (M : Multisegment) : Type :=
  Σ i : Fin M.numSegs, Fin (M.seg i).cuspRank

/-- Full basis index type `(i, a, j)` (`0 ≤ j < s_i`) of the Weil–Deligne space of `M`. -/
abbrev MultisegmentIdx (M : Multisegment) : Type :=
  Σ i : Fin M.numSegs, Fin (M.seg i).cuspRank × Fin (M.seg i).segLen

/-- Concrete finite-dimensional complex vector space underlying the local reciprocity Weil–Deligne
representation of `M`. -/
abbrev MultisegmentSpace (M : Multisegment) : Type :=
  MultisegmentIdx M → ℂ

/-- Geometric Frobenius scale character $\chi_q : \mathrm{Multiplicative}(\mathbb{Z}) \to
\mathbb{C}^\times$ sending $\mathrm{ofAdd}(m) \mapsto q^{-m}$, matching the $\chi$-monodromy
convention $\rho(w) \circ N = \chi_q(w) (N \circ \rho(w))$. -/
noncomputable def frobScaleChar (q : ℝ) (hq : 0 < q) : Multiplicative ℤ →* ℂˣ :=
  zpowersHom ℂˣ (OffprimeFrobeniusPurity.qScalarUnit q hq)⁻¹

/-- Evaluation of `frobScaleChar q hq` on `w : Multiplicative ℤ`. -/
@[scoped simp] theorem frobScaleChar_apply (q : ℝ) (hq : 0 < q) (w : Multiplicative ℤ) :
    frobScaleChar q hq w = (OffprimeFrobeniusPurity.qScalarUnit q hq)⁻¹ ^ w.toAdd := rfl

/-- For $q > 1$, `frobScaleChar q _ (Multiplicative.ofAdd 1)` has infinite order in
$\mathbb{C}^\times$. -/
theorem not_isOfFinOrder_frobScaleChar {q : ℝ} (hq : 1 < q) :
    ¬ IsOfFinOrder (frobScaleChar q (zero_lt_one.trans hq) (Multiplicative.ofAdd (1 : ℤ))) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm, hpow⟩
  have hw := congrArg (OffprimeFrobeniusPurity.frobWeight q) hpow
  rw [OffprimeFrobeniusPurity.frobWeight_npow, OffprimeFrobeniusPurity.frobWeight_one,
    frobScaleChar_apply, toAdd_ofAdd, zpow_one, OffprimeFrobeniusPurity.frobWeight_inv,
    OffprimeFrobeniusPurity.frobWeight_qScalarUnit hq] at hw
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

/-- Real $q$-power exponent $((n - 1)/2 + t_i + j - (s_i - 1)/2)$ of geometric Frobenius on basis
coordinate `idx = ⟨i, a, j⟩`. -/
noncomputable def recExp (M : Multisegment) (idx : MultisegmentIdx M) : ℝ :=
  ((M.totalRank : ℝ) - 1) / 2 + (M.seg idx.1).twist +
    (idx.2.2 : ℝ) - (((M.seg idx.1).segLen : ℝ) - 1) / 2

/-- Monodromy weight grading $k = 2j - s_i + 1 \in \{-(s_i - 1), \dots, +(s_i - 1)\}$ at `idx`. -/
def monodromyGrad (M : Multisegment) (idx : MultisegmentIdx M) : ℤ :=
  2 * (idx.2.2 : ℤ) - ((M.seg idx.1).segLen : ℤ) + 1

/-- Relation `2 * recExp M idx = (n - 1) + 2 * t_i + monodromyGrad M idx`. -/
theorem two_mul_recExp_eq (M : Multisegment) (idx : MultisegmentIdx M) :
    2 * recExp M idx =
      (M.totalRank : ℝ) - 1 + 2 * (M.seg idx.1).twist + (monodromyGrad M idx : ℝ) := by
  unfold recExp monodromyGrad
  push_cast
  ring

/-- Unit-step shift `recExp M ⟨i, a, j + 1⟩ = recExp M ⟨i, a, j⟩ + 1` along a segment block. -/
theorem recExp_succ {M : Multisegment} {i : Fin M.numSegs} {a : Fin (M.seg i).cuspRank}
    {j : Fin (M.seg i).segLen} (hj : (j : ℕ) + 1 < (M.seg i).segLen) :
    recExp M ⟨i, a, ⟨(j : ℕ) + 1, hj⟩⟩ = recExp M ⟨i, a, j⟩ + 1 := by
  unfold recExp
  dsimp only
  push_cast
  ring

/-- Geometric Frobenius eigenvalue $u_{i,a} \cdot q^{\mathrm{recExp}(M, \mathrm{idx})} \in
\mathbb{C}^\times$ at coordinate `idx`. -/
noncomputable def recEigenval (q : ℝ) (hq : 0 < q) (M : Multisegment)
    (idx : MultisegmentIdx M) : ℂˣ :=
  (M.seg idx.1).baseEig idx.2.1 * OffprimeFrobeniusPurity.qRpowUnit q hq (recExp M idx)

/-- Step identity `recEigenval(j) = q⁻¹ * recEigenval(j + 1)` along each Jordan chain. -/
theorem recEigenval_step (q : ℝ) (hq : 0 < q) {M : Multisegment} {i : Fin M.numSegs}
    {a : Fin (M.seg i).cuspRank} {j : Fin (M.seg i).segLen}
    (hj : (j : ℕ) + 1 < (M.seg i).segLen) :
    recEigenval q hq M ⟨i, a, j⟩ =
      (OffprimeFrobeniusPurity.qScalarUnit q hq)⁻¹ *
        recEigenval q hq M ⟨i, a, ⟨(j : ℕ) + 1, hj⟩⟩ := by
  unfold recEigenval
  dsimp only
  rw [recExp_succ hj, OffprimeFrobeniusPurity.qRpowUnit_add,
    ← OffprimeFrobeniusPurity.qScalarUnit_eq_qRpowUnit_one]
  set u := (M.seg i).baseEig a
  set r := OffprimeFrobeniusPurity.qRpowUnit q hq (recExp M ⟨i, a, j⟩)
  set s := OffprimeFrobeniusPurity.qScalarUnit q hq
  calc
    u * r = s⁻¹ * s * (u * r) := by rw [inv_mul_cancel, one_mul]
    _ = s⁻¹ * (u * (r * s)) := by
      rw [mul_assoc s⁻¹ s (u * r), mul_comm s (u * r), mul_assoc u r s]

/-- Concrete diagonal representation $\rho_{\mathrm{rec}}$ of $\mathrm{Multiplicative}(\mathbb{Z})$
on `MultisegmentSpace M` generated by geometric Frobenius. -/
noncomputable def recRep (q : ℝ) (hq : 0 < q) (M : Multisegment) :
    Representation ℂ (Multiplicative ℤ) (MultisegmentSpace M) where
  toFun w :=
    { toFun x idx := ((recEigenval q hq M idx ^ w.toAdd : ℂˣ) : ℂ) * x idx
      map_add' x y := funext fun idx ↦ mul_add _ (x idx) (y idx)
      map_smul' c x := funext fun idx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := LinearMap.ext fun x ↦ funext fun idx ↦ by simp
  map_mul' w₁ w₂ := LinearMap.ext fun x ↦ funext fun idx ↦ by
    rw [mul_apply_eq_comp]
    simp only [toAdd_mul, zpow_add, Units.val_mul, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/-- Coordinatewise evaluation of `recRep q hq M`. -/
@[scoped simp] theorem recRep_apply (q : ℝ) (hq : 0 < q) (M : Multisegment)
    (w : Multiplicative ℤ) (x : MultisegmentSpace M) (idx : MultisegmentIdx M) :
    recRep q hq M w x idx = ((recEigenval q hq M idx ^ w.toAdd : ℂˣ) : ℂ) * x idx := rfl

/-- Concrete Jordan-shift monodromy endomorphism $N_{\mathrm{rec}}$ on `MultisegmentSpace M`
sending basis vector $e_{i, a, j+1} \mapsto e_{i, a, j}$ and $e_{i, a, 0} \mapsto 0$. -/
def recMonodromy (M : Multisegment) : Module.End ℂ (MultisegmentSpace M) where
  toFun x idx :=
    if hj : (idx.2.2 : ℕ) + 1 < (M.seg idx.1).segLen then
      x ⟨idx.1, idx.2.1, ⟨(idx.2.2 : ℕ) + 1, hj⟩⟩
    else
      0
  map_add' x y := funext fun idx ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c x := funext fun idx ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]

/-- Coordinatewise evaluation of `recMonodromy M`. -/
@[scoped simp] theorem recMonodromy_apply (M : Multisegment) (x : MultisegmentSpace M)
    (idx : MultisegmentIdx M) :
    recMonodromy M x idx =
      if hj : (idx.2.2 : ℕ) + 1 < (M.seg idx.1).segLen then
        x ⟨idx.1, idx.2.1, ⟨(idx.2.2 : ℕ) + 1, hj⟩⟩
      else 0 := rfl

/-- Exact iterate formula `(recMonodromy M ^ k) x ⟨i, a, j⟩ = x ⟨i, a, j + k⟩` when `j + k < s_i`
and `0` otherwise. -/
theorem recMonodromy_pow_apply (M : Multisegment) (k : ℕ) (x : MultisegmentSpace M)
    (idx : MultisegmentIdx M) :
    (recMonodromy M ^ k) x idx =
      if hjk : (idx.2.2 : ℕ) + k < (M.seg idx.1).segLen then
        x ⟨idx.1, idx.2.1, ⟨(idx.2.2 : ℕ) + k, hjk⟩⟩
      else 0 := by
  induction k generalizing x idx with
  | zero =>
    simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    rcases idx with ⟨i, a, j⟩
    dsimp only
    by_cases hjk1 : (j : ℕ) + (k + 1) < (M.seg i).segLen
    · have hjk : (j : ℕ) + k < (M.seg i).segLen := by omega
      have hstep : ((j : ℕ) + k) + 1 < (M.seg i).segLen := by omega
      rw [dite_eq_left hjk1, dite_eq_left hjk, recMonodromy_apply]
      dsimp only
      rw [dite_eq_left hstep]
      have hfin :
          (⟨((j : ℕ) + k) + 1, hstep⟩ : Fin (M.seg i).segLen) = ⟨(j : ℕ) + (k + 1), hjk1⟩ :=
        Fin.ext (Nat.add_assoc (j : ℕ) k 1)
      rw [hfin]
    · rw [dite_eq_right hjk1]
      by_cases hjk : (j : ℕ) + k < (M.seg i).segLen
      · have hstep : ¬ (((j : ℕ) + k) + 1 < (M.seg i).segLen) := by omega
        rw [dite_eq_left hjk, recMonodromy_apply]
        dsimp only
        rw [dite_eq_right hstep]
      · rw [dite_eq_right hjk]

/-- Whenever `B` bounds all segment lengths `(M.seg i).segLen ≤ B`, `recMonodromy M ^ B = 0`. -/
theorem recMonodromy_pow_eq_zero_of_bound (M : Multisegment) {B : ℕ}
    (hB : ∀ i : Fin M.numSegs, (M.seg i).segLen ≤ B) :
    recMonodromy M ^ B = 0 := by
  refine LinearMap.ext fun x ↦ funext fun idx ↦ ?_
  rw [recMonodromy_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hnot : ¬ ((idx.2.2 : ℕ) + B < (M.seg idx.1).segLen) := by
    have hi := hB idx.1
    omega
  exact dite_eq_right hnot

/-- Nilpotency of `recMonodromy M` for every `Multisegment`. -/
theorem isNilpotent_recMonodromy (M : Multisegment) :
    IsNilpotent (recMonodromy M) := by
  refine ⟨∑ i : Fin M.numSegs, (M.seg i).segLen, recMonodromy_pow_eq_zero_of_bound M fun i ↦ ?_⟩
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (M.seg j).segLen) (Finset.mem_univ i)

/-- `recMonodromy M` satisfies the `frobScaleChar`-monodromy commutation identity
$\rho_{\mathrm{rec}}(w) \circ N_{\mathrm{rec}} = \chi_q(w)(N_{\mathrm{rec}} \circ
\rho_{\mathrm{rec}}(w))$ in `Representation.IsMonodromy`. -/
theorem isMonodromy_recRep (q : ℝ) (hq : 0 < q) (M : Multisegment) :
    (recRep q hq M).IsMonodromy (frobScaleChar q hq) (recMonodromy M) := by
  rw [Representation.isMonodromy_iff]
  intro w
  refine LinearMap.ext fun x ↦ funext fun ⟨i, a, j⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    recRep_apply, recMonodromy_apply, frobScaleChar_apply]
  split_ifs with hj
  · rw [recEigenval_step q hq hj, mul_zpow, Units.val_mul]
    ring
  · ring

/-- **Genuine `Representation.IsWeilDeligne` Instantiation.** For every $q > 0$ and every
`M : Multisegment`, the local reciprocity pair `(recRep q hq M, recMonodromy M)` is a Weil–Deligne
representation relative to `frobScaleChar q hq`. -/
theorem isWeilDeligne_recRep (q : ℝ) (hq : 0 < q) (M : Multisegment) :
    (recRep q hq M).IsWeilDeligne (frobScaleChar q hq) (recMonodromy M) :=
  Representation.isWeilDeligne_iff.mpr ⟨isNilpotent_recMonodromy M, isMonodromy_recRep q hq M⟩

/-! ### 2. Jordan Kernel Filtration, Hard Lefschetz, & Ramanujan Temperedness (`Thm. 1.2`) -/

/-- Truncated basis index subtype `{ idx : MultisegmentIdx M // (idx.2.2 : ℕ) < k }` parametrizing
$\ker(N_{\mathrm{rec}}^k)$. -/
abbrev KerPowIdx (M : Multisegment) (k : ℕ) : Type :=
  { idx : MultisegmentIdx M // (idx.2.2 : ℕ) < k }

/-- Explicit `ℂ`-linear isomorphism between `LinearMap.ker (recMonodromy M ^ k)` and functions on
the truncated segment coordinates `KerPowIdx M k`. -/
def kerPowLinearEquiv (M : Multisegment) (k : ℕ) :
    LinearMap.ker (recMonodromy M ^ k) ≃ₗ[ℂ] (KerPowIdx M k → ℂ) where
  toFun v p := v.1 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun idx ↦ if h : (idx.2.2 : ℕ) < k then f ⟨idx, h⟩ else 0, by
      rw [LinearMap.mem_ker]
      ext idx
      rw [recMonodromy_pow_apply, Pi.zero_apply]
      dsimp only
      split_ifs with hjk hlt
      · omega
      · rfl
      · rfl⟩
  left_inv v := by
    ext ⟨i, a, m⟩
    dsimp only
    split_ifs with hm
    · rfl
    · have hv := congrFun (LinearMap.mem_ker.mp v.2)
        ⟨i, a, ⟨(m : ℕ) - k, by omega⟩⟩
      rw [recMonodromy_pow_apply, Pi.zero_apply] at hv
      dsimp only at hv
      have hsub : (m : ℕ) - k + k < (M.seg i).segLen := by omega
      rw [dite_eq_left hsub] at hv
      have hfin : (⟨(m : ℕ) - k + k, hsub⟩ : Fin (M.seg i).segLen) = m := by
        apply Fin.ext
        dsimp only
        omega
      rw [hfin] at hv
      exact hv.symm
  right_inv f := funext fun ⟨idx, h⟩ ↦ dite_eq_left h

private def finLtMinEquiv (s k : ℕ) : { j : Fin s // (j : ℕ) < k } ≃ Fin (min k s) where
  toFun p := ⟨p.1.1, lt_min p.2 p.1.2⟩
  invFun q := ⟨⟨q.1, lt_of_lt_of_le q.2 (min_le_right k s)⟩,
    lt_of_lt_of_le q.2 (min_le_left k s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def kerPowSigmaEquiv (M : Multisegment) (k : ℕ) :
    KerPowIdx M k ≃
      Σ i : Fin M.numSegs, Fin (M.seg i).cuspRank × Fin (min k (M.seg i).segLen) where
  toFun p := ⟨p.1.1, p.1.2.1, finLtMinEquiv (M.seg p.1.1).segLen k ⟨p.1.2.2, p.2⟩⟩
  invFun q :=
    let j := (finLtMinEquiv (M.seg q.1).segLen k).symm q.2.2
    ⟨⟨q.1, q.2.1, j.1⟩, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Exact Jordan Kernel Dimension Formula.** For every $k \in \mathbb{N}$,
$\dim_{\mathbb{C}} \ker(N_{\mathrm{rec}}^k) = \sum_{i} r_i \min(k, s_i)$. -/
theorem finrank_ker_recMonodromy_pow (M : Multisegment) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (recMonodromy M ^ k)) =
      ∑ i : Fin M.numSegs, (M.seg i).cuspRank * min k (M.seg i).segLen := by
  rw [(kerPowLinearEquiv M k).finrank_eq, Module.finrank_pi,
    Fintype.card_congr (kerPowSigmaEquiv M k), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Jordan Block Multiplicity Reconstruction.** For every $k \ge 1$, the successive kernel
dimension jump $\dim \ker(N^k) - \dim \ker(N^{k-1})$ equals $\sum_{s_i \ge k} r_i$. -/
theorem finrank_ker_diff_eq_sum_ge (M : Multisegment) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (LinearMap.ker (recMonodromy M ^ k)) -
        Module.finrank ℂ (LinearMap.ker (recMonodromy M ^ (k - 1))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M.numSegs ↦ k ≤ (M.seg i).segLen),
        (M.seg i).cuspRank := by
  rw [finrank_ker_recMonodromy_pow, finrank_ker_recMonodromy_pow]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin M.numSegs)),
      (M.seg i).cuspRank * min (k - 1) (M.seg i).segLen ≤
        (M.seg i).cuspRank * min k (M.seg i).segLen :=
    fun i _ ↦ Nat.mul_le_mul_left _ (min_le_min_right _ (Nat.sub_le k 1))
  have hsum_add :
      (∑ i : Fin M.numSegs,
          ((M.seg i).cuspRank * min k (M.seg i).segLen -
            (M.seg i).cuspRank * min (k - 1) (M.seg i).segLen)) +
        ∑ i : Fin M.numSegs, (M.seg i).cuspRank * min (k - 1) (M.seg i).segLen =
      ∑ i : Fin M.numSegs, (M.seg i).cuspRank * min k (M.seg i).segLen := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hle i hi)
  rw [← hsum_add, Nat.add_sub_cancel, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with his
  · have hmin1 : min k (M.seg i).segLen = k := min_eq_left his
    have hmin2 : min (k - 1) (M.seg i).segLen = k - 1 := min_eq_left (by omega)
    rw [hmin1, hmin2, ← Nat.mul_sub_left_distrib]
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk1, mul_one]
  · have hmin1 : min k (M.seg i).segLen = (M.seg i).segLen := min_eq_right (by omega)
    have hmin2 : min (k - 1) (M.seg i).segLen = (M.seg i).segLen := min_eq_right (by omega)
    rw [hmin1, hmin2, Nat.sub_self]

/-- Subtype of basis indices sitting in monodromy-graded weight $+k$ ($k \in \mathbb{N}$). -/
abbrev PosGradIdx (M : Multisegment) (k : ℕ) : Type :=
  { idx : MultisegmentIdx M // monodromyGrad M idx = (k : ℤ) }

/-- Subtype of basis indices sitting in monodromy-graded weight $-k$ ($k \in \mathbb{N}$). -/
abbrev NegGradIdx (M : Multisegment) (k : ℕ) : Type :=
  { idx : MultisegmentIdx M // monodromyGrad M idx = -(k : ℤ) }

/-- Combinatorial Hard Lefschetz bijection sending each $+k$-graded coordinate
`⟨i, a, m⟩` (`2m - s_i + 1 = k`) to `⟨i, a, m - k⟩` (`2(m - k) - s_i + 1 = -k`). -/
def hardLefschetzIdxEquiv (M : Multisegment) (k : ℕ) :
    PosGradIdx M k ≃ NegGradIdx M k where
  toFun p :=
    ⟨⟨p.1.1, p.1.2.1, ⟨(p.1.2.2 : ℕ) - k, by
      have hp := p.2
      unfold monodromyGrad at hp
      have hm := p.1.2.2.isLt
      omega⟩⟩, by
      have hp := p.2
      have hm := p.1.2.2.isLt
      unfold monodromyGrad at hp ⊢
      dsimp only
      omega⟩
  invFun q :=
    ⟨⟨q.1.1, q.1.2.1, ⟨(q.1.2.2 : ℕ) + k, by
      have hq := q.2
      unfold monodromyGrad at hq
      omega⟩⟩, by
      have hq := q.2
      unfold monodromyGrad at hq ⊢
      dsimp only
      omega⟩
  left_inv p := by
    rcases p with ⟨⟨i, a, m⟩, hp⟩
    have hp' : 2 * ((m : ℕ) : ℤ) - ((M.seg i).segLen : ℤ) + 1 = (k : ℤ) := hp
    have hm := m.isLt
    apply Subtype.ext
    dsimp only
    refine congrArg (Sigma.mk i) (congrArg (Prod.mk a) (Fin.ext ?_))
    dsimp only
    omega
  right_inv q := by
    rcases q with ⟨⟨i, a, j⟩, _⟩
    apply Subtype.ext
    dsimp only
    refine congrArg (Sigma.mk i) (congrArg (Prod.mk a) (Fin.ext ?_))
    dsimp only
    omega

/-- **Hard Lefschetz Linear Isomorphism $\mathrm{Gr}_{+k}^M \simeq \mathrm{Gr}_{-k}^M$ Induced by
$N_{\mathrm{rec}}^k$.** Embedding a $+k$-graded vector into `MultisegmentSpace M`, applying
`recMonodromy M ^ k`, and restricting to `-k`-graded coordinates yields a `ℂ`-linear isomorphism. -/
def hardLefschetzEquiv (M : Multisegment) (k : ℕ) :
    (PosGradIdx M k → ℂ) ≃ₗ[ℂ] (NegGradIdx M k → ℂ) where
  toFun f q :=
    (recMonodromy M ^ k)
      (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then f ⟨idx, h⟩ else 0) q.1
  map_add' f g := funext fun q ↦ by
    have hsum :
        (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then (f + g) ⟨idx, h⟩ else 0) =
          (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then f ⟨idx, h⟩ else 0) +
            (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then g ⟨idx, h⟩ else 0) := by
      ext idx
      simp only [Pi.add_apply]
      split_ifs
      · rfl
      · rw [add_zero]
    rw [hsum, map_add, Pi.add_apply]
    rfl
  map_smul' c f := funext fun q ↦ by
    have hsmul :
        (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then (c • f) ⟨idx, h⟩ else 0) =
          c • (fun idx ↦ if h : monodromyGrad M idx = (k : ℤ) then f ⟨idx, h⟩ else 0) := by
      ext idx
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rfl
      · rw [mul_zero]
    rw [hsmul, map_smul, Pi.smul_apply, RingHom.id_apply]
    rfl
  invFun g p := g (hardLefschetzIdxEquiv M k p)
  left_inv f := funext fun p ↦ by
    rcases p with ⟨⟨i, a, m⟩, hp⟩
    have hm := m.isLt
    have hp' : 2 * ((m : ℕ) : ℤ) - ((M.seg i).segLen : ℤ) + 1 = (k : ℤ) := hp
    have hlt_mk : (m : ℕ) - k < (M.seg i).segLen := by omega
    have hsub_lt : (m : ℕ) - k + k < (M.seg i).segLen := by omega
    have hhl :
        (hardLefschetzIdxEquiv M k ⟨⟨i, a, m⟩, hp⟩).1 = ⟨i, a, ⟨(m : ℕ) - k, hlt_mk⟩⟩ := rfl
    dsimp only
    rw [hhl, recMonodromy_pow_apply]
    dsimp only
    rw [dite_eq_left hsub_lt]
    have hidx : (⟨i, a, ⟨(m : ℕ) - k + k, hsub_lt⟩⟩ : MultisegmentIdx M) = ⟨i, a, m⟩ := by
      refine congrArg (Sigma.mk i) (congrArg (Prod.mk a) (Fin.ext ?_))
      dsimp only
      omega
    rw [hidx, dite_eq_left hp]
  right_inv g := funext fun q ↦ by
    rcases q with ⟨⟨i, a, j⟩, hq⟩
    have hq' : 2 * ((j : ℕ) : ℤ) - ((M.seg i).segLen : ℤ) + 1 = -(k : ℤ) := hq
    have hjk : (j : ℕ) + k < (M.seg i).segLen := by omega
    have hpos : monodromyGrad M ⟨i, a, ⟨(j : ℕ) + k, hjk⟩⟩ = (k : ℤ) := by
      change 2 * (((j : ℕ) + k : ℕ) : ℤ) - ((M.seg i).segLen : ℤ) + 1 = (k : ℤ)
      omega
    dsimp only
    rw [recMonodromy_pow_apply]
    dsimp only
    rw [dite_eq_left hjk, dite_eq_left hpos]
    congr 1
    apply Subtype.ext
    dsimp only [hardLefschetzIdxEquiv]
    refine congrArg (Sigma.mk i) (congrArg (Prod.mk a) (Fin.ext ?_))
    dsimp only
    omega

/-- Equal dimension $\dim_{\mathbb{C}} \mathrm{Gr}_{+k}^M = \dim_{\mathbb{C}} \mathrm{Gr}_{-k}^M$
of opposite monodromy-graded weight spaces induced by `hardLefschetzEquiv`. -/
theorem finrank_posGrad_eq_finrank_negGrad (M : Multisegment) (k : ℕ) :
    Module.finrank ℂ (PosGradIdx M k → ℂ) = Module.finrank ℂ (NegGradIdx M k → ℂ) :=
  (hardLefschetzEquiv M k).finrank_eq

/-- Direct evaluation of `OffprimeFrobeniusPurity.frobWeight` on `recEigenval`: for $q > 1$ and
unitary base eigenvalue, `frobWeight q (recEigenval ...) = (n - 1) + 2 * t_i + monodromyGrad`. -/
theorem frobWeight_recEigenval {q : ℝ} (hq : 1 < q) {M : Multisegment}
    (idx : MultisegmentIdx M) (hu : ‖((M.seg idx.1).baseEig idx.2.1 : ℂ)‖ = 1) :
    OffprimeFrobeniusPurity.frobWeight q (recEigenval q (zero_lt_one.trans hq) M idx) =
      (M.totalRank : ℝ) - 1 + 2 * (M.seg idx.1).twist + (monodromyGrad M idx : ℝ) := by
  unfold recEigenval
  rw [OffprimeFrobeniusPurity.frobWeight_mul,
    OffprimeFrobeniusPurity.frobWeight_of_norm_eq_one q hu, zero_add,
    OffprimeFrobeniusPurity.frobWeight_qRpowUnit hq, two_mul_recExp_eq]

/-- **Caraiani Monodromy-Weight Purity Predicate.** Every coordinate `idx` of monodromy grading
`k = monodromyGrad M idx` has Frobenius $q$-weight equal to `(n - 1) + k`. -/
def IsMonodromyWeightPure (q : ℝ) (hq : 0 < q) (M : Multisegment) : Prop :=
  ∀ idx : MultisegmentIdx M,
    OffprimeFrobeniusPurity.frobWeight q (recEigenval q hq M idx) =
      (M.totalRank : ℝ) - 1 + (monodromyGrad M idx : ℝ)

/-- **Caraiani's Off-Prime Ramanujan Temperedness Theorem (`Duke Math. J.` 161, Thm. 1.2).**
For $q > 1$ and any well-formed multisegment $M$ of rank $n \ge 2$, `M` satisfies monodromy-weight
purity `IsMonodromyWeightPure` if and only if `M` is tempered (`∀ i, (M.seg i).twist = 0`). -/
theorem isMonodromyWeightPure_iff_tempered {q : ℝ} (hq : 1 < q) {M : Multisegment}
    (hwf : IsWellFormedMultisegment M) :
    IsMonodromyWeightPure q (zero_lt_one.trans hq) M ↔ IsTemperedMultisegment M := by
  constructor
  · intro hpure i
    have huni := hwf.2.2 i
    let idx0 : MultisegmentIdx M := ⟨i, ⟨0, huni.1⟩, ⟨0, huni.2.1⟩⟩
    have hw1 := hpure idx0
    have hw2 := frobWeight_recEigenval hq idx0 (huni.2.2 ⟨0, huni.1⟩)
    linarith
  · intro htemp idx
    have huni := hwf.2.2 idx.1
    rw [frobWeight_recEigenval hq idx (huni.2.2 idx.2.1), htemp idx.1]
    ring

/-- **Exact Ramanujan Norm on Unramified Constituents.** On every unramified segment (`segLen = 1`)
of a well-formed monodromy-weight pure multisegment ($q > 1$), every Frobenius eigenvalue `α` has
exact middle-degree Ramanujan norm `‖(α : ℂ)‖ = q ^ (((n : ℝ) - 1) / 2)` and normalized central
norm `‖(α : ℂ)‖ * q ^ ((1 - (n : ℝ)) / 2) = 1`. -/
theorem ramanujan_norm_of_unramified_segment {q : ℝ} (hq : 1 < q) {M : Multisegment}
    (hpure : IsMonodromyWeightPure q (zero_lt_one.trans hq) M)
    {i : Fin M.numSegs} (hunram : (M.seg i).segLen = 1)
    (a : Fin (M.seg i).cuspRank) (j : Fin (M.seg i).segLen) :
    ‖(recEigenval q (zero_lt_one.trans hq) M ⟨i, a, j⟩ : ℂ)‖ =
        q ^ (((M.totalRank : ℝ) - 1) / 2) ∧
      ‖(recEigenval q (zero_lt_one.trans hq) M ⟨i, a, j⟩ : ℂ)‖ *
          q ^ ((1 - (M.totalRank : ℝ)) / 2) = 1 := by
  have hj0 : (j : ℕ) = 0 := by
    have hjlt := j.isLt
    omega
  have hgrad : monodromyGrad M ⟨i, a, j⟩ = 0 := by
    unfold monodromyGrad
    dsimp only
    omega
  have hw := hpure ⟨i, a, j⟩
  rw [hgrad, Int.cast_zero, add_zero] at hw
  have hnorm := (OffprimeFrobeniusPurity.frobWeight_eq_iff_norm hq _ _).mp hw
  refine ⟨hnorm, ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [hnorm, ← Real.rpow_add hq0]
  have hexp : ((M.totalRank : ℝ) - 1) / 2 + (1 - (M.totalRank : ℝ)) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- **Global Frobenius Weight Interval $[0, 2(n - 1)]$.** Every Frobenius eigenvalue of a
well-formed monodromy-weight pure multisegment of rank $n \ge 2$ ($q > 1$) has archimedean weight
in the closed interval $[0, 2(n - 1)]$. -/
theorem global_frobWeight_interval_of_pure {q : ℝ} (hq : 1 < q) {M : Multisegment}
    (hwf : IsWellFormedMultisegment M)
    (hpure : IsMonodromyWeightPure q (zero_lt_one.trans hq) M)
    (idx : MultisegmentIdx M) :
    0 ≤ OffprimeFrobeniusPurity.frobWeight q (recEigenval q (zero_lt_one.trans hq) M idx) ∧
      OffprimeFrobeniusPurity.frobWeight q (recEigenval q (zero_lt_one.trans hq) M idx) ≤
        2 * ((M.totalRank : ℝ) - 1) := by
  have huni := hwf.2.2 idx.1
  have hsum_eq : multisegmentRankSum M = M.totalRank := hwf.2.1
  have hs_le_n : (M.seg idx.1).segLen ≤ M.totalRank := by
    have hle1 : (M.seg idx.1).segLen ≤ (M.seg idx.1).cuspRank * (M.seg idx.1).segLen :=
      Nat.le_mul_of_pos_left _ huni.1
    have hle2 : (M.seg idx.1).cuspRank * (M.seg idx.1).segLen ≤ multisegmentRankSum M :=
      Finset.single_le_sum
        (f := fun m : Fin M.numSegs ↦ (M.seg m).cuspRank * (M.seg m).segLen)
        (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ idx.1)
    omega
  have hj_lt := idx.2.2.isLt
  have hgrad_lo : -((M.totalRank : ℤ) - 1) ≤ monodromyGrad M idx := by
    unfold monodromyGrad
    omega
  have hgrad_hi : monodromyGrad M idx ≤ (M.totalRank : ℤ) - 1 := by
    unfold monodromyGrad
    omega
  have hlo_r : -((M.totalRank : ℝ) - 1) ≤ (monodromyGrad M idx : ℝ) := by exact_mod_cast hgrad_lo
  have hhi_r : (monodromyGrad M idx : ℝ) ≤ (M.totalRank : ℝ) - 1 := by exact_mod_cast hgrad_hi
  rw [hpure idx]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Full Local-Global Monodromy Alignment Beyond $F$-Semisimplification (`Thm. 1.1`) -/

/-- Multiset of all Frobenius eigenvalues (with multiplicity) of `recRep q hq M`, encoding the
Frobenius semisimplification $\mathrm{WD}(\cdot)^{\mathrm{F\text{-}ss}}$. -/
noncomputable def frobEigenMultiset (q : ℝ) (hq : 0 < q) (M : Multisegment) : Multiset ℂˣ :=
  (Finset.univ : Finset (MultisegmentIdx M)).val.map (recEigenval q hq M)

/-- Associated Grothendieck class in `OffprimeFrobeniusPurity.VirtualFrobModule`. -/
noncomputable def frobVirtualModule (q : ℝ) (hq : 0 < q) (M : Multisegment) :
    OffprimeFrobeniusPurity.VirtualFrobModule :=
  ⟨frobEigenMultiset q hq M, 0⟩

/-- Virtual dimension of `frobVirtualModule q hq M` equals `multisegmentRankSum M`. -/
theorem virtualDim_frobVirtualModule (q : ℝ) (hq : 0 < q) (M : Multisegment) :
    OffprimeFrobeniusPurity.virtualDim (frobVirtualModule q hq M) =
      (multisegmentRankSum M : ℤ) := by
  rw [frobVirtualModule, OffprimeFrobeniusPurity.virtualDim_mk]
  unfold frobEigenMultiset multisegmentRankSum
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Multiset.card_zero,
    Nat.cast_zero, sub_zero, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

/-- Two multisegments have Grothendieck-equivalent `frobVirtualModule`s in $K_0$ if and only if
their Frobenius semisimplification multisets `frobEigenMultiset` coincide. -/
theorem grothendieckEquiv_frobVirtualModule_iff (q : ℝ) (hq : 0 < q) (M₁ M₂ : Multisegment) :
    OffprimeFrobeniusPurity.GrothendieckEquiv
      (frobVirtualModule q hq M₁) (frobVirtualModule q hq M₂) ↔
      frobEigenMultiset q hq M₁ = frobEigenMultiset q hq M₂ := by
  rw [OffprimeFrobeniusPurity.grothendieckEquiv_iff_add_eq]
  simp [frobVirtualModule]

/-- Elementary segment pair `(segLen, baseEig)` attached to `p : ElemIdx M`. -/
def elemParam (M : Multisegment) (p : ElemIdx M) : ℕ × ℂˣ :=
  ((M.seg p.1).segLen, (M.seg p.1).baseEig p.2)

/-- Multiset of all elementary `(segLen, baseEig)` pairs occurring in `M`. -/
def elemMultiset (M : Multisegment) : Multiset (ℕ × ℂˣ) :=
  (Finset.univ : Finset (ElemIdx M)).val.map (elemParam M)

/-- Symmetric Frobenius weight ladder $\{u \cdot q^{((n-1) + 2j - (s-1))/2}\}_{0 \le j < s}$
contributed by a single elementary tempered segment `p = (s, u)`. -/
noncomputable def segLadder (q : ℝ) (hq : 0 < q) (n : ℕ) (p : ℕ × ℂˣ) : Multiset ℂˣ :=
  (Finset.univ : Finset (Fin p.1)).val.map fun j : Fin p.1 ↦
    p.2 * OffprimeFrobeniusPurity.qRpowUnit q hq (((n : ℝ) - 1 + 2 * (j : ℝ) - ((p.1 : ℝ) - 1)) / 2)

private def elemSigmaEquiv (M : Multisegment) :
    (Σ p : ElemIdx M, Fin (M.seg p.1).segLen) ≃ MultisegmentIdx M where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On any tempered multisegment, `frobEigenMultiset` decomposes as the multiset bind of
`segLadder` over `elemMultiset M`. -/
theorem frobEigenMultiset_eq_bind_segLadder (q : ℝ) (hq : 0 < q) {M : Multisegment}
    (htemp : IsTemperedMultisegment M) :
    frobEigenMultiset q hq M = (elemMultiset M).bind (segLadder q hq M.totalRank) := by
  unfold frobEigenMultiset elemMultiset segLadder elemParam
  have huniv :
      (Finset.univ : Finset (MultisegmentIdx M)).val =
        ((Finset.univ : Finset (ElemIdx M)).sigma
          fun p ↦ (Finset.univ : Finset (Fin (M.seg p.1).segLen))).val.map (elemSigmaEquiv M) := by
    have hfin :
        (Finset.univ : Finset (MultisegmentIdx M)) =
          ((Finset.univ : Finset (ElemIdx M)).sigma
            fun p ↦ (Finset.univ : Finset (Fin (M.seg p.1).segLen))).map
            (elemSigmaEquiv M).toEmbedding := by
      ext idx
      simp
    exact congrArg Finset.val hfin
  rw [huniv, Multiset.map_map]
  dsimp only [Finset.sigma, Multiset.sigma]
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun p _ ↦ ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  change (M.seg p.1).baseEig p.2 *
      OffprimeFrobeniusPurity.qRpowUnit q hq
        (((M.totalRank : ℝ) - 1) / 2 + (M.seg p.1).twist +
          (j : ℝ) - (((M.seg p.1).segLen : ℝ) - 1) / 2) =
    (M.seg p.1).baseEig p.2 *
      OffprimeFrobeniusPurity.qRpowUnit q hq
        (((M.totalRank : ℝ) - 1 + 2 * (j : ℝ) - (((M.seg p.1).segLen : ℝ) - 1)) / 2)
  rw [htemp p.1]
  congr 2
  ring

private lemma frobWeight_segLadder_mem {q : ℝ} (hq : 1 < q) {n : ℕ} {p : ℕ × ℂˣ}
    (hu : ‖(p.2 : ℂ)‖ = 1) (j : Fin p.1) :
    OffprimeFrobeniusPurity.frobWeight q
      (p.2 * OffprimeFrobeniusPurity.qRpowUnit q (zero_lt_one.trans hq)
        (((n : ℝ) - 1 + 2 * (j : ℝ) - ((p.1 : ℝ) - 1)) / 2)) =
      (n : ℝ) - 1 + 2 * (j : ℝ) - ((p.1 : ℝ) - 1) := by
  rw [OffprimeFrobeniusPurity.frobWeight_mul,
    OffprimeFrobeniusPurity.frobWeight_of_norm_eq_one q hu, zero_add,
    OffprimeFrobeniusPurity.frobWeight_qRpowUnit hq]
  ring

private lemma exists_max_segLen {S : Multiset (ℕ × ℂˣ)} (hS : S ≠ 0) :
    ∃ p ∈ S, ∀ r ∈ S, r.1 ≤ p.1 := by
  classical
  have hne : S.toFinset.Nonempty := by
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hS
    exact ⟨p, Multiset.mem_toFinset.mpr hp⟩
  obtain ⟨p, hp, hmax⟩ := S.toFinset.exists_max_image Prod.fst hne
  exact ⟨p, Multiset.mem_toFinset.mp hp, fun r hr ↦ hmax r (Multiset.mem_toFinset.mpr hr)⟩

/-- **Descending Segment-Ladder Peeling Uniqueness.** For $q > 1$, two multisets `S₁, S₂` of
unitary elementary segments `(s, u)` ($s \ge 1, \|u\| = 1$) whose symmetric weight ladders have
identical union `S₁.bind (segLadder ...) = S₂.bind (segLadder ...)` are equal (`S₁ = S₂`). -/
theorem elemMultiset_eq_of_bind_segLadder_eq {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∀ {S₁ S₂ : Multiset (ℕ × ℂˣ)},
      (∀ p ∈ S₁, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1) →
      (∀ p ∈ S₂, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1) →
      S₁.bind (segLadder q (zero_lt_one.trans hq) n) =
        S₂.bind (segLadder q (zero_lt_one.trans hq) n) →
      S₁ = S₂ := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq
  suffices hmain : ∀ c : ℕ, ∀ {S₁ S₂ : Multiset (ℕ × ℂˣ)}, S₁.card = c →
      (∀ p ∈ S₁, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1) →
      (∀ p ∈ S₂, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1) →
      S₁.bind (segLadder q hq0 n) = S₂.bind (segLadder q hq0 n) → S₁ = S₂ by
    intro S₁ S₂ h1 h2 hbind
    exact hmain S₁.card rfl h1 h2 hbind
  intro c
  induction c with
  | zero =>
    intro S₁ S₂ hc0 h1 h2 hbind
    have hS1 : S₁ = 0 := Multiset.card_eq_zero.mp hc0
    subst hS1
    by_contra hS2
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hS2)
    have hp1 := (h2 p hp).1
    let j0 : Fin p.1 := ⟨0, hp1⟩
    have hmem :
        p.2 * OffprimeFrobeniusPurity.qRpowUnit q hq0
          (((n : ℝ) - 1 + 2 * (j0 : ℝ) - ((p.1 : ℝ) - 1)) / 2) ∈
          S₂.bind (segLadder q hq0 n) :=
      Multiset.mem_bind.mpr ⟨p, hp, Multiset.mem_map.mpr ⟨j0, Finset.mem_univ j0, rfl⟩⟩
    rw [← hbind] at hmem
    simp at hmem
  | succ c ih =>
    intro S₁ S₂ hc h1 h2 hbind
    have hS1_ne : S₁ ≠ 0 := by
      intro h0
      rw [h0] at hc
      simp at hc
    obtain ⟨p, hp_mem, hp_max⟩ := exists_max_segLen hS1_ne
    have hp_uni := h1 p hp_mem
    let jtop : Fin p.1 := ⟨p.1 - 1, Nat.sub_lt hp_uni.1 zero_lt_one⟩
    let αmax : ℂˣ :=
      p.2 * OffprimeFrobeniusPurity.qRpowUnit q hq0
        (((n : ℝ) - 1 + 2 * (jtop : ℝ) - ((p.1 : ℝ) - 1)) / 2)
    have hα_in1 : αmax ∈ S₁.bind (segLadder q hq0 n) :=
      Multiset.mem_bind.mpr ⟨p, hp_mem, Multiset.mem_map.mpr ⟨jtop, Finset.mem_univ jtop, rfl⟩⟩
    have hα_wt :
        OffprimeFrobeniusPurity.frobWeight q αmax = (n : ℝ) - 1 + ((p.1 : ℝ) - 1) := by
      rw [frobWeight_segLadder_mem hq hp_uni.2 jtop]
      have hjv : (jtop : ℝ) = (p.1 : ℝ) - 1 := by
        dsimp only [jtop]
        rw [Nat.cast_sub hp_uni.1]
        norm_num
      rw [hjv]
      ring
    have hub1 : ∀ β ∈ S₁.bind (segLadder q hq0 n),
        OffprimeFrobeniusPurity.frobWeight q β ≤ (n : ℝ) - 1 + ((p.1 : ℝ) - 1) := by
      intro β hβ
      obtain ⟨r, hr, hβr⟩ := Multiset.mem_bind.mp hβ
      obtain ⟨jr, _, rfl⟩ := Multiset.mem_map.mp hβr
      rw [frobWeight_segLadder_mem hq (h1 r hr).2 jr]
      have hr_le : (r.1 : ℝ) ≤ p.1 := by exact_mod_cast hp_max r hr
      have hjr_le : (jr : ℝ) ≤ (r.1 : ℝ) - 1 := by
        have hlt := jr.isLt
        have hle_nat : (jr : ℕ) + 1 ≤ r.1 := hlt
        have hcast : ((jr : ℕ) : ℝ) + 1 ≤ r.1 := by exact_mod_cast hle_nat
        linarith
      linarith
    have hp2_max : ∀ r ∈ S₂, r.1 ≤ p.1 := by
      intro r hr
      have hr_uni := h2 r hr
      let jrt : Fin r.1 := ⟨r.1 - 1, Nat.sub_lt hr_uni.1 zero_lt_one⟩
      let βr : ℂˣ :=
        r.2 * OffprimeFrobeniusPurity.qRpowUnit q hq0
          (((n : ℝ) - 1 + 2 * (jrt : ℝ) - ((r.1 : ℝ) - 1)) / 2)
      have hβr_in2 : βr ∈ S₂.bind (segLadder q hq0 n) :=
        Multiset.mem_bind.mpr ⟨r, hr, Multiset.mem_map.mpr ⟨jrt, Finset.mem_univ jrt, rfl⟩⟩
      rw [← hbind] at hβr_in2
      have hle := hub1 βr hβr_in2
      rw [frobWeight_segLadder_mem hq hr_uni.2 jrt] at hle
      have hjv : (jrt : ℝ) = (r.1 : ℝ) - 1 := by
        dsimp only [jrt]
        rw [Nat.cast_sub hr_uni.1]
        norm_num
      rw [hjv] at hle
      have hreal : (r.1 : ℝ) ≤ p.1 := by linarith
      exact_mod_cast hreal
    have hα_in2 : αmax ∈ S₂.bind (segLadder q hq0 n) := hbind ▸ hα_in1
    obtain ⟨r, hr_mem, hα_r⟩ := Multiset.mem_bind.mp hα_in2
    obtain ⟨jr, _, hα_eq⟩ := Multiset.mem_map.mp hα_r
    have hr_uni := h2 r hr_mem
    have hwt_eq := congrArg (OffprimeFrobeniusPurity.frobWeight q) hα_eq
    rw [frobWeight_segLadder_mem hq hr_uni.2 jr, hα_wt] at hwt_eq
    have hr_le_p : r.1 ≤ p.1 := hp2_max r hr_mem
    have hjr_lt : (jr : ℕ) < r.1 := jr.isLt
    have hnat_eq : r.1 = p.1 ∧ (jr : ℕ) = p.1 - 1 := by
      have hr_r : (r.1 : ℝ) ≤ p.1 := by exact_mod_cast hr_le_p
      have hj_r : (jr : ℝ) ≤ (r.1 : ℝ) - 1 := by
        have hcast : ((jr : ℕ) : ℝ) + 1 ≤ r.1 := by exact_mod_cast hjr_lt
        linarith
      have h1_r : (r.1 : ℝ) = p.1 := by linarith
      have h2_r : (jr : ℝ) = (p.1 : ℝ) - 1 := by linarith
      have hr_nat : r.1 = p.1 := by exact_mod_cast h1_r
      have hj_nat : (jr : ℕ) + 1 = p.1 := by
        have hcast2 : ((jr : ℕ) + 1 : ℝ) = p.1 := by linarith
        exact_mod_cast hcast2
      exact ⟨hr_nat, by omega⟩
    have hexp_eq :
        (((n : ℝ) - 1 + 2 * (jr : ℝ) - ((r.1 : ℝ) - 1)) / 2) =
          (((n : ℝ) - 1 + 2 * (jtop : ℝ) - ((p.1 : ℝ) - 1)) / 2) := by
      have hr_cast : (r.1 : ℝ) = (p.1 : ℝ) := by exact_mod_cast hnat_eq.1
      have hjtop_nat : (jtop : ℕ) = p.1 - 1 := rfl
      have hj_cast : ((jr : ℕ) : ℝ) = ((jtop : ℕ) : ℝ) := by
        rw [hnat_eq.2, hjtop_nat]
      linarith
    have hu_eq : r.2 = p.2 := by
      dsimp only [αmax] at hα_eq
      rw [hexp_eq] at hα_eq
      exact mul_right_cancel hα_eq
    have hr_eq_p : r = p := Prod.ext hnat_eq.1 hu_eq
    have hp_mem2 : p ∈ S₂ := hr_eq_p ▸ hr_mem
    have hcons1 := Multiset.cons_erase hp_mem
    have hcons2 := Multiset.cons_erase hp_mem2
    have hbind_erase :
        (S₁.erase p).bind (segLadder q hq0 n) = (S₂.erase p).bind (segLadder q hq0 n) := by
      rw [← hcons1, ← hcons2, Multiset.cons_bind, Multiset.cons_bind] at hbind
      exact add_left_cancel hbind
    have hcard_erase : (S₁.erase p).card = c := by
      have hcc := congrArg Multiset.card hcons1
      rw [Multiset.card_cons, hc] at hcc
      omega
    have herase_eq := ih hcard_erase
      (fun x hx ↦ h1 x (Multiset.mem_of_mem_erase hx))
      (fun x hx ↦ h2 x (Multiset.mem_of_mem_erase hx))
      hbind_erase
    rw [← hcons1, ← hcons2, herase_eq]

/-- Fiberwise bijection between `ElemIdx M₁` and `ElemIdx M₂` preserving `(segLen, baseEig)`
whenever `elemMultiset M₁ = elemMultiset M₂`. -/
noncomputable def elemIdxEquivOfMultisetEq {M₁ M₂ : Multisegment}
    (heq : elemMultiset M₁ = elemMultiset M₂) :
    { φ : ElemIdx M₁ ≃ ElemIdx M₂ // ∀ p : ElemIdx M₁, elemParam M₂ (φ p) = elemParam M₁ p } := by
  classical
  have hcard : ∀ v : ℕ × ℂˣ,
      Fintype.card { p : ElemIdx M₁ // elemParam M₁ p = v } =
        Fintype.card { q : ElemIdx M₂ // elemParam M₂ q = v } := by
    intro v
    have hcnt := congrArg (Multiset.count v) heq
    unfold elemMultiset at hcnt
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change ((Finset.univ.filter fun a ↦ elemParam M₁ a = v).val).card =
      ((Finset.univ.filter fun a ↦ elemParam M₂ a = v).val).card
    rw [Finset.filter_val, Finset.filter_val]
    have heq1 :
        (Finset.univ : Finset (ElemIdx M₁)).val.filter (fun a ↦ elemParam M₁ a = v) =
          (Finset.univ : Finset (ElemIdx M₁)).val.filter (fun a ↦ v = elemParam M₁ a) := by
      congr 1
      ext a
      exact eq_comm
    have heq2 :
        (Finset.univ : Finset (ElemIdx M₂)).val.filter (fun a ↦ elemParam M₂ a = v) =
          (Finset.univ : Finset (ElemIdx M₂)).val.filter (fun a ↦ v = elemParam M₂ a) := by
      congr 1
      ext a
      exact eq_comm
    rw [heq1, heq2]
    exact hcnt
  let fib (v : ℕ × ℂˣ) :
      { p : ElemIdx M₁ // elemParam M₁ p = v } ≃ { q : ElemIdx M₂ // elemParam M₂ q = v } :=
    Fintype.equivOfCardEq (hcard v)
  let φ : ElemIdx M₁ ≃ ElemIdx M₂ :=
    (Equiv.sigmaFiberEquiv (elemParam M₁)).symm.trans
      ((Equiv.sigmaCongrRight fib).trans (Equiv.sigmaFiberEquiv (elemParam M₂)))
  refine ⟨φ, fun p ↦ ?_⟩
  exact (fib (elemParam M₁ p) ⟨p, rfl⟩).2

/-- Induced coordinate bijection `MultisegmentIdx M₁ ≃ MultisegmentIdx M₂` preserving segment
coordinates `(j : ℕ)` and `elemParam`. -/
def multisegmentIdxEquivOfElem {M₁ M₂ : Multisegment} (φ : ElemIdx M₁ ≃ ElemIdx M₂)
    (hφ : ∀ p : ElemIdx M₁, elemParam M₂ (φ p) = elemParam M₁ p) :
    MultisegmentIdx M₁ ≃ MultisegmentIdx M₂ where
  toFun idx :=
    let p : ElemIdx M₁ := ⟨idx.1, idx.2.1⟩
    have hlen : (M₁.seg p.1).segLen = (M₂.seg (φ p).1).segLen :=
      (congrArg Prod.fst (hφ p)).symm
    ⟨(φ p).1, (φ p).2, idx.2.2.cast hlen⟩
  invFun idx₂ :=
    let q : ElemIdx M₂ := ⟨idx₂.1, idx₂.2.1⟩
    have hlen : (M₂.seg q.1).segLen = (M₁.seg (φ.symm q).1).segLen := by
      have hp := congrArg Prod.fst (hφ (φ.symm q))
      rwa [φ.apply_symm_apply] at hp
    ⟨(φ.symm q).1, (φ.symm q).2, idx₂.2.2.cast hlen⟩
  left_inv idx := by
    rcases idx with ⟨i, a, j⟩
    dsimp only
    suffices ∀ (r : ElemIdx M₁) (hr : r = ⟨i, a⟩) (j' : Fin (M₁.seg r.1).segLen),
        (j' : ℕ) = (j : ℕ) → (⟨r.1, r.2, j'⟩ : MultisegmentIdx M₁) = ⟨i, a, j⟩ by
      exact this (φ.symm (φ ⟨i, a⟩)) (φ.symm_apply_apply ⟨i, a⟩) _ rfl
    rintro _ rfl j' hj'
    exact congrArg (Sigma.mk i) (congrArg (Prod.mk a) (Fin.ext hj'))
  right_inv idx₂ := by
    rcases idx₂ with ⟨i₂, a₂, j₂⟩
    dsimp only
    suffices ∀ (r : ElemIdx M₂) (hr : r = ⟨i₂, a₂⟩) (j' : Fin (M₂.seg r.1).segLen),
        (j' : ℕ) = (j₂ : ℕ) → (⟨r.1, r.2, j'⟩ : MultisegmentIdx M₂) = ⟨i₂, a₂, j₂⟩ by
      exact this (φ (φ.symm ⟨i₂, a₂⟩)) (φ.apply_symm_apply ⟨i₂, a₂⟩) _ rfl
    rintro _ rfl j' hj'
    exact congrArg (Sigma.mk i₂) (congrArg (Prod.mk a₂) (Fin.ext hj'))

/-- Explicit `Representation.Equiv` intertwining BOTH Frobenius `recRep` AND monodromy
`recMonodromy` (`IsWeilDeligneHom`) from an elementary-segment bijection between tempered
multisegments of equal ambient rank. -/
noncomputable def weilDeligneEquivOfElem {q : ℝ} (hq : 0 < q) {M₁ M₂ : Multisegment}
    (hrank : M₁.totalRank = M₂.totalRank)
    (htemp₁ : IsTemperedMultisegment M₁) (htemp₂ : IsTemperedMultisegment M₂)
    (φ : ElemIdx M₁ ≃ ElemIdx M₂)
    (hφ : ∀ p : ElemIdx M₁, elemParam M₂ (φ p) = elemParam M₁ p) :
    { e : (recRep q hq M₁).Equiv (recRep q hq M₂) //
      e.toIntertwiningMap.IsWeilDeligneHom (recMonodromy M₁) (recMonodromy M₂) } := by
  let π := multisegmentIdxEquivOfElem φ hφ
  have heig : ∀ idx₁ : MultisegmentIdx M₁,
      recEigenval q hq M₂ (π idx₁) = recEigenval q hq M₁ idx₁ := by
    rintro ⟨i₁, a₁, j₁⟩
    have hp := hφ ⟨i₁, a₁⟩
    have hlen : (M₂.seg (φ ⟨i₁, a₁⟩).1).segLen = (M₁.seg i₁).segLen := congrArg Prod.fst hp
    have hbase : (M₂.seg (φ ⟨i₁, a₁⟩).1).baseEig (φ ⟨i₁, a₁⟩).2 = (M₁.seg i₁).baseEig a₁ :=
      congrArg Prod.snd hp
    change (M₂.seg (φ ⟨i₁, a₁⟩).1).baseEig (φ ⟨i₁, a₁⟩).2 *
        OffprimeFrobeniusPurity.qRpowUnit q hq
          (((M₂.totalRank : ℝ) - 1) / 2 + (M₂.seg (φ ⟨i₁, a₁⟩).1).twist +
            ((j₁ : ℕ) : ℝ) - (((M₂.seg (φ ⟨i₁, a₁⟩).1).segLen : ℝ) - 1) / 2) =
      (M₁.seg i₁).baseEig a₁ *
        OffprimeFrobeniusPurity.qRpowUnit q hq
          (((M₁.totalRank : ℝ) - 1) / 2 + (M₁.seg i₁).twist +
            ((j₁ : ℕ) : ℝ) - (((M₁.seg i₁).segLen : ℝ) - 1) / 2)
    rw [hbase, hrank, htemp₁ i₁, htemp₂ (φ ⟨i₁, a₁⟩).1, hlen]
  let linE : MultisegmentSpace M₁ ≃ₗ[ℂ] MultisegmentSpace M₂ :=
    { toFun := fun x b ↦ x (π.symm b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y a ↦ y (π a)
      left_inv := fun x ↦ funext fun a ↦ congrArg x (π.symm_apply_apply a)
      right_inv := fun y ↦ funext fun b ↦ congrArg y (π.apply_symm_apply b) }
  have hinter : ∀ g : Multiplicative ℤ,
      linE.toLinearMap ∘ₗ recRep q hq M₁ g = recRep q hq M₂ g ∘ₗ linE.toLinearMap := by
    intro g
    refine LinearMap.ext fun x ↦ funext fun idx₂ ↦ ?_
    change ((recEigenval q hq M₁ (π.symm idx₂) ^ g.toAdd : ℂˣ) : ℂ) * x (π.symm idx₂) =
      ((recEigenval q hq M₂ idx₂ ^ g.toAdd : ℂˣ) : ℂ) * x (π.symm idx₂)
    have he := heig (π.symm idx₂)
    rw [π.apply_symm_apply] at he
    rw [he]
  let repE : (recRep q hq M₁).Equiv (recRep q hq M₂) := Representation.Equiv.mk linE hinter
  refine ⟨repE, ?_⟩
  rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
  refine LinearMap.ext fun x ↦ funext fun ⟨i₂, a₂, j₂⟩ ↦ ?_
  let p₁ := φ.symm ⟨i₂, a₂⟩
  have hlen : (M₂.seg i₂).segLen = (M₁.seg p₁.1).segLen := by
    have hp := congrArg Prod.fst (hφ p₁)
    rwa [φ.apply_symm_apply] at hp
  change (if hj' : (j₂ : ℕ) + 1 < (M₁.seg p₁.1).segLen then
      x ⟨p₁.1, p₁.2, ⟨(j₂ : ℕ) + 1, hj'⟩⟩ else 0) =
    if hj : (j₂ : ℕ) + 1 < (M₂.seg i₂).segLen then
      x (π.symm ⟨i₂, a₂, ⟨(j₂ : ℕ) + 1, hj⟩⟩) else 0
  by_cases hj : (j₂ : ℕ) + 1 < (M₂.seg i₂).segLen
  · have hj₁ : (j₂ : ℕ) + 1 < (M₁.seg p₁.1).segLen := hlen ▸ hj
    rw [dite_eq_left hj₁, dite_eq_left hj]
    rfl
  · have hj₁ : ¬ ((j₂ : ℕ) + 1 < (M₁.seg p₁.1).segLen) := hlen ▸ hj
    rw [dite_eq_right hj₁, dite_eq_right hj]

/-- **Caraiani's Full Off-Prime Weil–Deligne Monodromy Alignment Theorem (`Duke Math. J.` 161,
Thm. 1.1).** Let $q > 1$ and let $M_1, M_2$ be well-formed multisegments of equal rank $n \ge 2$
both satisfying Caraiani's monodromy-weight purity `IsMonodromyWeightPure` and having identical
Frobenius semisimplification `frobEigenMultiset q _ M₁ = frobEigenMultiset q _ M₂`. Then:
1. Their elementary segment multisets `(segLen, baseEig)` coincide (`elemMultiset M₁ =
   elemMultiset M₂`).
2. Their nilpotent Jordan filtrations satisfy
   $\dim_{\mathbb{C}} \ker(N_1^k) = \dim_{\mathbb{C}} \ker(N_2^k)$ for every $k \in \mathbb{N}$.
3. There exists a `Representation.Equiv` between `recRep q _ M₁` and `recRep q _ M₂` satisfying
   `Representation.IntertwiningMap.IsWeilDeligneHom (recMonodromy M₁) (recMonodromy M₂)`,
   intertwining BOTH geometric Frobenius AND the monodromy operator $N$. -/
theorem caraiani_monodromy_alignment {q : ℝ} (hq : 1 < q) {M₁ M₂ : Multisegment}
    (hwf₁ : IsWellFormedMultisegment M₁) (hwf₂ : IsWellFormedMultisegment M₂)
    (hrank : M₁.totalRank = M₂.totalRank)
    (hpure₁ : IsMonodromyWeightPure q (zero_lt_one.trans hq) M₁)
    (hpure₂ : IsMonodromyWeightPure q (zero_lt_one.trans hq) M₂)
    (hfss :
      frobEigenMultiset q (zero_lt_one.trans hq) M₁ =
        frobEigenMultiset q (zero_lt_one.trans hq) M₂) :
    elemMultiset M₁ = elemMultiset M₂ ∧
      (∀ k : ℕ,
        Module.finrank ℂ (LinearMap.ker (recMonodromy M₁ ^ k)) =
          Module.finrank ℂ (LinearMap.ker (recMonodromy M₂ ^ k))) ∧
      ∃ e : (recRep q (zero_lt_one.trans hq) M₁).Equiv (recRep q (zero_lt_one.trans hq) M₂),
        e.toIntertwiningMap.IsWeilDeligneHom (recMonodromy M₁) (recMonodromy M₂) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have htemp₁ := (isMonodromyWeightPure_iff_tempered hq hwf₁).mp hpure₁
  have htemp₂ := (isMonodromyWeightPure_iff_tempered hq hwf₂).mp hpure₂
  rw [frobEigenMultiset_eq_bind_segLadder q hq0 htemp₁,
    frobEigenMultiset_eq_bind_segLadder q hq0 htemp₂, hrank] at hfss
  have helem_uni₁ : ∀ p ∈ elemMultiset M₁, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1 := by
    intro p hp
    obtain ⟨idx, _, rfl⟩ := Multiset.mem_map.mp hp
    have hu := hwf₁.2.2 idx.1
    exact ⟨hu.2.1, hu.2.2 idx.2⟩
  have helem_uni₂ : ∀ p ∈ elemMultiset M₂, 1 ≤ p.1 ∧ ‖(p.2 : ℂ)‖ = 1 := by
    intro p hp
    obtain ⟨idx, _, rfl⟩ := Multiset.mem_map.mp hp
    have hu := hwf₂.2.2 idx.1
    exact ⟨hu.2.1, hu.2.2 idx.2⟩
  have helem_eq := elemMultiset_eq_of_bind_segLadder_eq hq M₂.totalRank helem_uni₁ helem_uni₂ hfss
  obtain ⟨φ, hφ⟩ := elemIdxEquivOfMultisetEq helem_eq
  obtain ⟨e, he⟩ := weilDeligneEquivOfElem hq0 hrank htemp₁ htemp₂ φ hφ
  refine ⟨helem_eq, fun k ↦ ?_, ⟨e, he⟩⟩
  have hsymm := Representation.Equiv.symm_isWeilDeligneHom e he
  let kerEquiv :
      LinearMap.ker (recMonodromy M₁ ^ k) ≃ₗ[ℂ] LinearMap.ker (recMonodromy M₂ ^ k) :=
    { toFun := fun v ↦ ⟨e v.1, he.mem_ker_pow k v.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add e u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul e c v.1)
      invFun := fun w ↦ ⟨e.symm w.1, hsymm.mem_ker_pow k w.2⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  exact kerEquiv.finrank_eq

/-! ### 4. General-Rank Ground Realizations ($n = 2, 3, 4$) and Sharpness Counterexamples -/

/-- Closed ground producer: rank-2 Steinberg segment ($r = 1, s = 2, t = 0, u = 1$). -/
def steinbergSegRank2 : ZelevinskySegment :=
  ⟨1, 2, 0, fun _ ↦ 1⟩

/-- Closed ground producer: rank-2 supercuspidal segment ($r = 2, s = 1, t = 0, u = (1, -1)$). -/
def supercuspidalSegRank2 : ZelevinskySegment :=
  ⟨2, 1, 0, ![1, -1]⟩

/-- Closed ground producer: rank-3 Steinberg segment ($r = 1, s = 3, t = 0, u = 1$). -/
def steinbergSegRank3 : ZelevinskySegment :=
  ⟨1, 3, 0, fun _ ↦ 1⟩

/-- Closed ground producer: rank-1 unramified sign segment ($r = 1, s = 1, t = 0, u = -1$). -/
def unramifiedSignSeg : ZelevinskySegment :=
  ⟨1, 1, 0, fun _ ↦ -1⟩

/-- Closed ground producer: low-twist impure rank-1 segment ($t = -1/2, s = 1, u = 1$). -/
noncomputable def impureLowSeg : ZelevinskySegment :=
  ⟨1, 1, -(1 / 2), fun _ ↦ 1⟩

/-- Closed ground producer: high-twist impure rank-1 segment ($t = +1/2, s = 1, u = 1$). -/
noncomputable def impureHighSeg : ZelevinskySegment :=
  ⟨1, 1, 1 / 2, fun _ ↦ 1⟩

/-- Closed ground producer: positive complementary-series segment ($t = 1/4, s = 1, u = 1$). -/
noncomputable def compSeriesPosSeg : ZelevinskySegment :=
  ⟨1, 1, 1 / 4, fun _ ↦ 1⟩

/-- Closed ground producer: negative complementary-series segment ($t = -1/4, s = 1, u = 1$). -/
noncomputable def compSeriesNegSeg : ZelevinskySegment :=
  ⟨1, 1, -(1 / 4), fun _ ↦ 1⟩

/-- Closed ground producer: rank-2 tempered Steinberg multisegment ($s = 2, N \neq 0, N^2 = 0$). -/
def steinbergMultiRank2 : Multisegment :=
  ⟨2, 1, fun _ ↦ steinbergSegRank2⟩

/-- Closed ground producer: rank-3 tempered mixed multisegment ($s_1 = 2 \oplus s_2 = 1$). -/
def mixedMultiRank3 : Multisegment :=
  ⟨3, 2, ![steinbergSegRank2, unramifiedSignSeg]⟩

/-- Closed ground producer: rank-4 tempered bi-Steinberg multisegment ($s_1 = 2 \oplus s_2 = 2$). -/
def bisteinbergMultiRank4 : Multisegment :=
  ⟨4, 2, ![steinbergSegRank2, steinbergSegRank2]⟩

/-- Closed ground producer for Sharpness Counterexample (a): rank-2 split impure multisegment
($s_1 = 1, t_1 = -1/2$ and $s_2 = 1, t_2 = +1/2$) with $N = 0$ and eigenvalues $\{1, q\}$. -/
noncomputable def splitImpureMultiRank2 : Multisegment :=
  ⟨2, 2, ![impureLowSeg, impureHighSeg]⟩

/-- Closed ground producer for Sharpness Counterexample (b): rank-2 complementary-series
multisegment ($t_1 = 1/4, t_2 = -1/4 \in (-1/2, 1/2)$) violating Ramanujan purity. -/
noncomputable def compSeriesMultiRank2 : Multisegment :=
  ⟨2, 2, ![compSeriesPosSeg, compSeriesNegSeg]⟩

/-- Unitary non-degeneracy of the rank-2 Steinberg segment `steinbergSegRank2`. -/
theorem isUnitarySegment_steinbergRank2 : IsUnitarySegment steinbergSegRank2 :=
  ⟨by decide, by decide, fun _ ↦ by simp [steinbergSegRank2]⟩

/-- Unitary non-degeneracy of the rank-2 supercuspidal segment `supercuspidalSegRank2`. -/
theorem isUnitarySegment_supercuspidalRank2 : IsUnitarySegment supercuspidalSegRank2 := by
  refine ⟨by decide, by decide, fun a ↦ ?_⟩
  fin_cases a
  · simp [supercuspidalSegRank2]
  · simp [supercuspidalSegRank2]

/-- Temperedness of `steinbergSegRank2`. -/
theorem isTemperedSegment_steinbergRank2 : IsTemperedSegment steinbergSegRank2 :=
  rfl

/-- Temperedness of `supercuspidalSegRank2`. -/
theorem isTemperedSegment_supercuspidalRank2 : IsTemperedSegment supercuspidalSegRank2 :=
  rfl

/-- Unitary non-degeneracy and temperedness of the rank-3 Steinberg segment `steinbergSegRank3`. -/
theorem isUnitarySegment_steinbergRank3 :
    IsUnitarySegment steinbergSegRank3 ∧ IsTemperedSegment steinbergSegRank3 :=
  ⟨⟨by decide, by decide, fun _ ↦ by simp [steinbergSegRank3]⟩, rfl⟩

/-- Temperedness of the rank-2 Steinberg multisegment `steinbergMultiRank2`. -/
theorem isTemperedMultisegment_steinbergRank2 : IsTemperedMultisegment steinbergMultiRank2 :=
  fun _ ↦ rfl

/-- Temperedness of the rank-3 mixed multisegment `mixedMultiRank3`. -/
theorem isTemperedMultisegment_mixedRank3 : IsTemperedMultisegment mixedMultiRank3 := by
  intro i
  fin_cases i
  · rfl
  · rfl

/-- Verification of `IsWellFormedMultisegment`, `IsWeilDeligne` at $q = 5$, monodromy-weight
purity, $N \neq 0$, and $N^2 = 0$ on `steinbergMultiRank2`. -/
theorem steinbergMultiRank2_properties :
    IsWellFormedMultisegment steinbergMultiRank2 ∧
      (recRep 5 (by norm_num) steinbergMultiRank2).IsWeilDeligne
        (frobScaleChar 5 (by norm_num)) (recMonodromy steinbergMultiRank2) ∧
      IsMonodromyWeightPure 5 (by norm_num) steinbergMultiRank2 ∧
      recMonodromy steinbergMultiRank2 ≠ 0 ∧
      recMonodromy steinbergMultiRank2 ^ 2 = 0 := by
  have hwf : IsWellFormedMultisegment steinbergMultiRank2 := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i
    exact ⟨by decide, by decide, fun _ ↦ by simp [steinbergMultiRank2, steinbergSegRank2]⟩
  refine ⟨hwf, isWeilDeligne_recRep 5 (by norm_num) steinbergMultiRank2,
    (isMonodromyWeightPure_iff_tempered (by norm_num : (1 : ℝ) < 5) hwf).mpr (fun _ ↦ rfl),
    ?_, recMonodromy_pow_eq_zero_of_bound steinbergMultiRank2 (fun _ ↦ le_rfl)⟩
  intro hzero
  let idx0 : MultisegmentIdx steinbergMultiRank2 :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  have heval := congrFun (LinearMap.congr_fun hzero (fun _ ↦ 1)) idx0
  rw [recMonodromy_apply, LinearMap.zero_apply, Pi.zero_apply] at heval
  have hlt : (idx0.2.2 : ℕ) + 1 < (steinbergMultiRank2.seg idx0.1).segLen := by decide
  rw [dite_eq_left hlt] at heval
  exact one_ne_zero heval

/-- Verification of `IsWellFormedMultisegment`, `IsWeilDeligne` at $q = 7$, monodromy-weight
purity, and Jordan kernel dimensions $\dim \ker N = 2$, $\dim \ker N^2 = 3$ on `mixedMultiRank3`. -/
theorem mixedMultiRank3_properties :
    IsWellFormedMultisegment mixedMultiRank3 ∧
      (recRep 7 (by norm_num) mixedMultiRank3).IsWeilDeligne
        (frobScaleChar 7 (by norm_num)) (recMonodromy mixedMultiRank3) ∧
      IsMonodromyWeightPure 7 (by norm_num) mixedMultiRank3 ∧
      Module.finrank ℂ (LinearMap.ker (recMonodromy mixedMultiRank3 ^ 1)) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (recMonodromy mixedMultiRank3 ^ 2)) = 3 := by
  have hwf : IsWellFormedMultisegment mixedMultiRank3 := by
    refine ⟨by decide, ?_, fun i ↦ ?_⟩
    · change ∑ i : Fin 2,
        (mixedMultiRank3.seg i).cuspRank * (mixedMultiRank3.seg i).segLen = 3
      rw [Fin.sum_univ_two]
      simp [mixedMultiRank3, steinbergSegRank2, unramifiedSignSeg]
    · fin_cases i
      · exact ⟨by decide, by decide, fun _ ↦ by simp [mixedMultiRank3, steinbergSegRank2]⟩
      · exact ⟨by decide, by decide, fun _ ↦ by simp [mixedMultiRank3, unramifiedSignSeg]⟩
  have htemp : IsTemperedMultisegment mixedMultiRank3 := fun i ↦ by
    fin_cases i
    · rfl
    · rfl
  refine ⟨hwf, isWeilDeligne_recRep 7 (by norm_num) mixedMultiRank3,
    (isMonodromyWeightPure_iff_tempered (by norm_num : (1 : ℝ) < 7) hwf).mpr htemp, ?_, ?_⟩
  · rw [finrank_ker_recMonodromy_pow]
    change ∑ i : Fin 2,
      (mixedMultiRank3.seg i).cuspRank * min 1 (mixedMultiRank3.seg i).segLen = 2
    rw [Fin.sum_univ_two]
    simp [mixedMultiRank3, steinbergSegRank2, unramifiedSignSeg]
  · rw [finrank_ker_recMonodromy_pow]
    change ∑ i : Fin 2,
      (mixedMultiRank3.seg i).cuspRank * min 2 (mixedMultiRank3.seg i).segLen = 3
    rw [Fin.sum_univ_two]
    simp [mixedMultiRank3, steinbergSegRank2, unramifiedSignSeg]

/-- Verification of `IsWellFormedMultisegment`, `IsWeilDeligne` at $q = 7$, monodromy-weight
purity, and Jordan kernel dimensions $\dim \ker N = 2$, $\dim \ker N^2 = 4$ on
`bisteinbergMultiRank4`. -/
theorem bisteinbergMultiRank4_properties :
    IsWellFormedMultisegment bisteinbergMultiRank4 ∧
      (recRep 7 (by norm_num) bisteinbergMultiRank4).IsWeilDeligne
        (frobScaleChar 7 (by norm_num)) (recMonodromy bisteinbergMultiRank4) ∧
      IsMonodromyWeightPure 7 (by norm_num) bisteinbergMultiRank4 ∧
      Module.finrank ℂ (LinearMap.ker (recMonodromy bisteinbergMultiRank4 ^ 1)) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (recMonodromy bisteinbergMultiRank4 ^ 2)) = 4 := by
  have hwf : IsWellFormedMultisegment bisteinbergMultiRank4 := by
    refine ⟨by decide, ?_, fun i ↦ ?_⟩
    · change ∑ i : Fin 2,
        (bisteinbergMultiRank4.seg i).cuspRank * (bisteinbergMultiRank4.seg i).segLen = 4
      rw [Fin.sum_univ_two]
      simp [bisteinbergMultiRank4, steinbergSegRank2]
    · fin_cases i
      · exact ⟨by decide, by decide, fun _ ↦ by simp [bisteinbergMultiRank4, steinbergSegRank2]⟩
      · exact ⟨by decide, by decide, fun _ ↦ by simp [bisteinbergMultiRank4, steinbergSegRank2]⟩
  have htemp : IsTemperedMultisegment bisteinbergMultiRank4 := fun i ↦ by
    fin_cases i
    · rfl
    · rfl
  refine ⟨hwf, isWeilDeligne_recRep 7 (by norm_num) bisteinbergMultiRank4,
    (isMonodromyWeightPure_iff_tempered (by norm_num : (1 : ℝ) < 7) hwf).mpr htemp, ?_, ?_⟩
  · rw [finrank_ker_recMonodromy_pow]
    change ∑ i : Fin 2,
      (bisteinbergMultiRank4.seg i).cuspRank * min 1 (bisteinbergMultiRank4.seg i).segLen = 2
    rw [Fin.sum_univ_two]
    simp [bisteinbergMultiRank4, steinbergSegRank2]
  · rw [finrank_ker_recMonodromy_pow]
    change ∑ i : Fin 2,
      (bisteinbergMultiRank4.seg i).cuspRank * min 2 (bisteinbergMultiRank4.seg i).segLen = 4
    rw [Fin.sum_univ_two]
    simp [bisteinbergMultiRank4, steinbergSegRank2]

private lemma splitImpure_cuspRank_pos (j : Fin 2) :
    0 < (splitImpureMultiRank2.seg j).cuspRank := by
  fin_cases j
  · decide
  · decide

private lemma splitImpure_segLen_pos (j : Fin 2) :
    0 < (splitImpureMultiRank2.seg j).segLen := by
  fin_cases j
  · decide
  · decide

private def steinbergToSplitIdx :
    MultisegmentIdx steinbergMultiRank2 ≃ MultisegmentIdx splitImpureMultiRank2 where
  toFun idx :=
    ⟨idx.2.2, ⟨0, splitImpure_cuspRank_pos idx.2.2⟩, ⟨0, splitImpure_segLen_pos idx.2.2⟩⟩
  invFun idx₂ := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, idx₂.1⟩
  left_inv idx := by
    rcases idx with ⟨i, a, j⟩
    fin_cases i
    fin_cases a
    rfl
  right_inv idx₂ := by
    rcases idx₂ with ⟨i₂, a₂, j₂⟩
    fin_cases i₂
    · fin_cases a₂
      fin_cases j₂
      rfl
    · fin_cases a₂
      fin_cases j₂
      rfl

/-- **Sharpness Counterexample (a): $F$-Semisimplification Fails to Determine $N$ Without
Monodromy-Weight Purity.** At $q = 5$ in rank $n = 2$, `steinbergMultiRank2` ($N \neq 0$) and
`splitImpureMultiRank2` ($N = 0$) are both genuine Weil–Deligne representations with **identical
Frobenius semisimplification** $\{5^0, 5^1\} = \{1, 5\}$, yet `splitImpureMultiRank2` violates
`IsMonodromyWeightPure` and NO `Representation.Equiv` between them satisfies `IsWeilDeligneHom`! -/
theorem semisimple_insufficient_without_purity :
    frobEigenMultiset 5 (by norm_num) steinbergMultiRank2 =
        frobEigenMultiset 5 (by norm_num) splitImpureMultiRank2 ∧
      recMonodromy splitImpureMultiRank2 = 0 ∧
      ¬ IsMonodromyWeightPure 5 (by norm_num) splitImpureMultiRank2 ∧
      ¬ ∃ e : (recRep 5 (by norm_num) steinbergMultiRank2).Equiv
            (recRep 5 (by norm_num) splitImpureMultiRank2),
          e.toIntertwiningMap.IsWeilDeligneHom
            (recMonodromy steinbergMultiRank2) (recMonodromy splitImpureMultiRank2) := by
  have hwf_split : IsWellFormedMultisegment splitImpureMultiRank2 := by
    refine ⟨by decide, ?_, fun i ↦ ?_⟩
    · change ∑ i : Fin 2,
        (splitImpureMultiRank2.seg i).cuspRank * (splitImpureMultiRank2.seg i).segLen = 2
      rw [Fin.sum_univ_two]
      simp [splitImpureMultiRank2, impureLowSeg, impureHighSeg]
    · fin_cases i
      · exact ⟨by decide, by decide, fun _ ↦ by simp [splitImpureMultiRank2, impureLowSeg]⟩
      · exact ⟨by decide, by decide, fun _ ↦ by simp [splitImpureMultiRank2, impureHighSeg]⟩
  have hN_split : recMonodromy splitImpureMultiRank2 = 0 := by
    have hpow := recMonodromy_pow_eq_zero_of_bound splitImpureMultiRank2 (B := 1) fun i ↦ by
      fin_cases i
      · decide
      · decide
    simpa only [pow_one] using hpow
  refine ⟨?_, hN_split, ?_, ?_⟩
  · unfold frobEigenMultiset
    have huniv :
        (Finset.univ : Finset (MultisegmentIdx splitImpureMultiRank2)) =
          (Finset.univ : Finset (MultisegmentIdx steinbergMultiRank2)).map
            steinbergToSplitIdx.toEmbedding := by
      ext y
      simp
    rw [congrArg Finset.val huniv, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun idx _ ↦ ?_
    rcases idx with ⟨i, a, j⟩
    fin_cases i
    fin_cases a
    fin_cases j
    · change recEigenval 5 _ steinbergMultiRank2
          ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ =
        recEigenval 5 _ splitImpureMultiRank2
          ⟨(0 : Fin 2), ⟨0, by decide⟩, ⟨0, by decide⟩⟩
      simp only [recEigenval, recExp, steinbergMultiRank2, steinbergSegRank2,
        splitImpureMultiRank2, impureLowSeg, Matrix.cons_val_zero]
      congr 2
      norm_num
    · change recEigenval 5 _ steinbergMultiRank2
          ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩ =
        recEigenval 5 _ splitImpureMultiRank2
          ⟨(1 : Fin 2), ⟨0, by decide⟩, ⟨0, by decide⟩⟩
      simp only [recEigenval, recExp, steinbergMultiRank2, steinbergSegRank2,
        splitImpureMultiRank2, impureHighSeg, Matrix.cons_val_one]
      congr 2
      norm_num
  · intro hpure
    have htemp := (isMonodromyWeightPure_iff_tempered (by norm_num : (1 : ℝ) < 5) hwf_split).mp
      hpure ⟨0, by decide⟩
    simp [splitImpureMultiRank2, impureLowSeg] at htemp
  · rintro ⟨e, he⟩
    rw [hN_split] at he
    have hN1_ne := steinbergMultiRank2_properties.2.2.2.1
    apply hN1_ne
    refine LinearMap.ext fun x ↦ funext fun idx ↦ ?_
    have happ := he.apply x
    simp only [LinearMap.zero_apply, Representation.Equiv.coe_toIntertwiningMap] at happ
    have hx0 : recMonodromy steinbergMultiRank2 x = 0 :=
      e.toLinearEquiv.map_eq_zero_iff.mp happ
    exact congrFun hx0 idx

/-- **Sharpness Counterexample (b): Complementary-Series Twist Violates Off-Prime Purity.**
At $q = 5$ in rank $n = 2$, `compSeriesMultiRank2` ($t = \pm 1/4 \in (-1/2, 1/2)$) is well-formed
and has Frobenius weights strictly inside $(0, 2)$ ($3/2$ and $1/2$), yet violates both
`IsTemperedMultisegment` and `IsMonodromyWeightPure`. -/
theorem compSeriesMultiRank2_violates_purity :
    IsWellFormedMultisegment compSeriesMultiRank2 ∧
      ¬ IsTemperedMultisegment compSeriesMultiRank2 ∧
      ¬ IsMonodromyWeightPure 5 (by norm_num) compSeriesMultiRank2 := by
  have hwf : IsWellFormedMultisegment compSeriesMultiRank2 := by
    refine ⟨by decide, ?_, fun i ↦ ?_⟩
    · change ∑ i : Fin 2,
        (compSeriesMultiRank2.seg i).cuspRank * (compSeriesMultiRank2.seg i).segLen = 2
      rw [Fin.sum_univ_two]
      simp [compSeriesMultiRank2, compSeriesPosSeg, compSeriesNegSeg]
    · fin_cases i
      · exact ⟨by decide, by decide, fun _ ↦ by simp [compSeriesMultiRank2, compSeriesPosSeg]⟩
      · exact ⟨by decide, by decide, fun _ ↦ by simp [compSeriesMultiRank2, compSeriesNegSeg]⟩
  have hnot_temp : ¬ IsTemperedMultisegment compSeriesMultiRank2 := by
    intro htemp
    have h0 := htemp ⟨0, by decide⟩
    simp [compSeriesMultiRank2, compSeriesPosSeg] at h0
  exact ⟨hwf, hnot_temp, fun hpure ↦
    hnot_temp ((isMonodromyWeightPure_iff_tempered (by norm_num : (1 : ℝ) < 5) hwf).mp hpure)⟩

end ShimuraVariety.ZelevinskyMonodromyAlignment
