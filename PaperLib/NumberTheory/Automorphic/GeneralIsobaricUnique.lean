module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import PaperLib.NumberTheory.Automorphic.MinimalShiftDetector

/-!
# Strong-Induction Uniqueness for Real-Shifted Isobaric Automorphic Representations
This module formalizes strong multiplicity one and summand-multiset uniqueness for general
real-shifted isobaric automorphic representations $A = \boxplus_{a = 1}^r (\pi_a \otimes
|\det|^{t_a})$ on $\mathrm{GL}_n(\mathbb{A}_F)$ matching outside a finite set $S$ of places.
## References
* H. Jacquet and J. A. Shalika (1981), *Amer. J. Math.* 103, 499--558 and 777--815, Theorem 4.4.
* J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, Chapter 3, Section 3.
* C. Mœglin and J.-L. Waldspurger (1989), *Ann. Sci. Éc. Norm. Supér.* (4) 22, 605--674.
-/
@[expose] public section
noncomputable section
namespace NumberTheory.Automorphic.GeneralIsobaricUnique

/-! ### 1. Cuspidal Pieces, Real-Shifted Summands, and General Isobaric Sums -/
/-- Unitary cuspidal automorphic constituent $\pi$ on $\mathrm{GL}_d(\mathbb{A}_F)$. -/
structure CuspidalPiece (Place : Type*) where
  /-- Global rank $d$ of the general linear group $\mathrm{GL}_d$. -/
  rank : ℕ
  /-- Local Satake parameter tuple $(\alpha_{\pi, v, 1}, \dots, \alpha_{\pi, v, d})$ at $v$. -/
  satake : Place → List ℂ
/-- Extensionality for `CuspidalPiece` across global rank and local Satake tuples. -/
@[scoped ext] theorem cuspidal_piece_ext {Place : Type*} :
    ∀ {π₁ π₂ : CuspidalPiece Place}, π₁.rank = π₂.rank → (∀ v, π₁.satake v = π₂.satake v) → π₁ = π₂
  | ⟨_, _⟩, ⟨_, _⟩, hr, hs => congrArg₂ CuspidalPiece.mk hr (funext hs)
/-- Classical decidable equality on `CuspidalPiece` for multiset and erase operations. -/
scoped instance instDecEqPiece {Place : Type*} : DecidableEq (CuspidalPiece Place) :=
  Classical.typeDecidableEq _
/-- Real-shifted cuspidal summand $\pi \otimes |\det|^t$ with real shift $t \in \mathbb{R}$. -/
structure IsobaricPiece (Place : Type*) where
  /-- Underlying unitary cuspidal automorphic constituent $\pi$. -/
  cusp : CuspidalPiece Place
  /-- Real determinant twist exponent $t \in \mathbb{R}$. -/
  shift : ℝ
/-- Extensionality for `IsobaricPiece` across its cuspidal constituent and real shift. -/
@[scoped ext] theorem isobaric_piece_ext {Place : Type*} :
    ∀ {u₁ u₂ : IsobaricPiece Place}, u₁.cusp = u₂.cusp → u₁.shift = u₂.shift → u₁ = u₂
  | ⟨_, _⟩, ⟨_, _⟩, hc, ht => congrArg₂ IsobaricPiece.mk hc ht
/-- Classical decidable equality on `IsobaricPiece` for list peeling and multiplicity counts. -/
scoped instance instDecEqSummand {Place : Type*} : DecidableEq (IsobaricPiece Place) :=
  Classical.typeDecidableEq _
/-- General real-shifted isobaric representation $A = \boxplus_a (\pi_a \otimes |\det|^{t_a})$. -/
structure IsobaricSum (Place : Type*) where
  /-- Ambient general linear rank $n$ of $\mathrm{GL}_n(\mathbb{A}_F)$. -/
  globalRank : ℕ
  /-- Formal list of real-shifted cuspidal summands $(\pi_a, t_a)$. -/
  summands : List (IsobaricPiece Place)
/-- Extensionality for `IsobaricSum` across ambient rank and summand list. -/
@[scoped ext] theorem isobaric_sum_ext {Place : Type*} :
    ∀ {A₁ A₂ : IsobaricSum Place}, A₁.globalRank = A₂.globalRank → A₁.summands = A₂.summands →
      A₁ = A₂
  | ⟨_, _⟩, ⟨_, _⟩, hr, hs => congrArg₂ IsobaricSum.mk hr hs
/-- Classical decidable equality on `IsobaricSum`. -/
scoped instance instDecEqIsobaric {Place : Type*} : DecidableEq (IsobaricSum Place) :=
  Classical.typeDecidableEq _
/-- Sum of cuspidal ranks $\sum_{a = 1}^r d_a$ across a list of shifted summands. -/
def totalRank {Place : Type*} (us : List (IsobaricPiece Place)) : ℕ :=
  (us.map (fun u => u.cusp.rank)).sum
/-- Total rank of the empty summand list is zero. -/
@[scoped simp] theorem total_rank_nil {Place : Type*} :
    totalRank ([] : List (IsobaricPiece Place)) = 0 := rfl
/-- Total rank of a cons summand list adds the head cuspidal rank. -/
@[scoped simp] theorem total_rank_cons {Place : Type*} (u : IsobaricPiece Place)
    (us : List (IsobaricPiece Place)) : totalRank (u :: us) = u.cusp.rank + totalRank us :=
  List.sum_cons
/-- Permutation invariance of `totalRank`. -/
theorem total_rank_perm {Place : Type*} {us₁ us₂ : List (IsobaricPiece Place)}
    (hp : List.Perm us₁ us₂) : totalRank us₁ = totalRank us₂ :=
  (hp.map (fun u : IsobaricPiece Place => u.cusp.rank)).sum_eq
/-- Prime-power unramified norm guard $q_v \ge 2$ at all places $v \notin S$. -/
def ValidPlaceNorm {Place : Type*} (S : Set Place) (q : Place → ℝ) : Prop := ∀ v, v ∉ S → 2 ≤ q v
/-- Unramified places satisfy $1 < q_v$, $0 < q_v$, and $0 < \log q_v$. -/
theorem place_norm_log_pos {Place : Type*} {S : Set Place} {q : Place → ℝ}
    (hq : ValidPlaceNorm S q) {v : Place} (hv : v ∉ S) :
    1 < q v ∧ 0 < q v ∧ 0 < Real.log (q v) :=
  have h1 : (1 : ℝ) < q v := by linarith [hq v hv]
  ⟨h1, by linarith, Real.log_pos h1⟩
/-- Unramified admissibility of a cuspidal constituent outside $S$ ($d \ge 1$, nonzero Satake). -/
def AdmissiblePiece {Place : Type*} (S : Set Place) (π : CuspidalPiece Place) : Prop :=
  1 ≤ π.rank ∧ (∀ v, v ∉ S → (π.satake v).length = π.rank) ∧
    (∀ v, v ∉ S → ∀ α ∈ π.satake v, α ≠ 0)
/-- Admissibility of a general real-shifted isobaric sum outside $S$. -/
def AdmissibleIsobaric {Place : Type*} (S : Set Place) (A : IsobaricSum Place) : Prop :=
  A.globalRank = totalRank A.summands ∧ ∀ u ∈ A.summands, AdmissiblePiece S u.cusp
/-- Peel one copy of a shifted summand $u_0$ from an isobaric representation $A$. -/
def peelSummand {Place : Type*} (A : IsobaricSum Place) (u₀ : IsobaricPiece Place) :
    IsobaricSum Place := ⟨A.globalRank - u₀.cusp.rank, A.summands.erase u₀⟩
/-- Membership of a summand splits `totalRank` additively under `List.erase`. -/
theorem total_rank_erase_add {Place : Type*} {us : List (IsobaricPiece Place)}
    {u₀ : IsobaricPiece Place} (hu : u₀ ∈ us) :
    totalRank (us.erase u₀) + u₀.cusp.rank = totalRank us := by
  rw [total_rank_perm (List.perm_cons_erase hu), total_rank_cons, Nat.add_comm]
/-- Peeling an occurring summand preserves `AdmissibleIsobaric` and decreases rank and length. -/
theorem admissible_peel_summand {Place : Type*} {S : Set Place} {A : IsobaricSum Place}
    {u₀ : IsobaricPiece Place} (hA : AdmissibleIsobaric S A) (hu : u₀ ∈ A.summands) :
    AdmissibleIsobaric S (peelSummand A u₀) ∧
    (peelSummand A u₀).summands.length + 1 = A.summands.length ∧
    (peelSummand A u₀).globalRank < A.globalRank := by
  have htot := total_rank_erase_add hu
  have hrk : (peelSummand A u₀).globalRank = totalRank (A.summands.erase u₀) := by
    simp only [peelSummand, hA.1, ← htot, Nat.add_sub_cancel]
  have hl : A.summands.length = (A.summands.erase u₀).length + 1 := by
    simpa using (List.perm_cons_erase hu).length_eq
  have hpos : 1 ≤ u₀.cusp.rank := (hA.2 u₀ hu).1
  have hlt : (peelSummand A u₀).globalRank < A.globalRank := by
    rw [hrk, hA.1, ← htot]
    omega
  exact ⟨⟨hrk, fun u hmem => hA.2 u (List.mem_of_mem_erase hmem)⟩,
    by simpa [peelSummand] using hl.symm, hlt⟩

/-! ### 2. Local Inverse Satake Polynomials in `Polynomial ℂ` and Peeling Cancellation -/
/-- Real-shifted Satake eigenvalue $\alpha \exp(-t \log q_v) \in \mathbb{C}$ at place norm $q_v$. -/
def shiftedEigen (qv t : ℝ) (α : ℂ) : ℂ := α * (Real.exp (-t * Real.log qv) : ℂ)
/-- Non-vanishing of `shiftedEigen` whenever $\alpha \neq 0$. -/
theorem shifted_eigen_ne_zero (qv t : ℝ) {α : ℂ} (hα : α ≠ 0) : shiftedEigen qv t α ≠ 0 :=
  mul_ne_zero hα (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-t * Real.log qv)))
/-- Elementary linear inverse Satake polynomial $1 - c X \in \mathbb{C}[X]$. -/
def linearSatakePoly (c : ℂ) : Polynomial ℂ := 1 - Polynomial.C c * Polynomial.X
/-- Constant-term normalization $(1 - c X)(0) = 1$. -/
@[scoped simp] theorem eval_zero_linear_satake (c : ℂ) :
    Polynomial.eval 0 (linearSatakePoly c) = 1 := by simp [linearSatakePoly]
/-- Pointwise evaluation formula $(1 - c X)(z) = 1 - c z$. -/
@[scoped simp] theorem eval_linear_satake (c z : ℂ) :
    Polynomial.eval z (linearSatakePoly c) = 1 - c * z := by simp [linearSatakePoly]
/-- Every linear inverse Satake factor $1 - c X$ is nonzero in $\mathbb{C}[X]$. -/
theorem linear_satake_ne_zero (c : ℂ) : linearSatakePoly c ≠ 0 :=
  fun h0 => by simpa using congrArg (Polynomial.eval 0) h0
/-- Exact polynomial degree $\deg(1 - c X) = 1$ whenever $c \neq 0$. -/
theorem nat_degree_linear_satake {c : ℂ} (hc : c ≠ 0) : (linearSatakePoly c).natDegree = 1 := by
  have hrew : linearSatakePoly c = Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
    ext k
    simp [linearSatakePoly, sub_eq_add_neg, add_comm]
  rw [hrew, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X (-c) (neg_ne_zero.mpr hc)]
/-- Local inverse Satake polynomial $P_v(X, \pi, t)$ of a single real-shifted summand. -/
def summandSatakePoly {Place : Type*} (q : Place → ℝ) (v : Place)
    (u : IsobaricPiece Place) : Polynomial ℂ :=
  ((u.cusp.satake v).map (fun α => linearSatakePoly (shiftedEigen (q v) u.shift α))).prod
/-- Local inverse Satake polynomial $\prod_{u \in us} P_v(X, u)$ of a summand list. -/
def listSatakePoly {Place : Type*} (q : Place → ℝ) (v : Place)
    (us : List (IsobaricPiece Place)) : Polynomial ℂ := (us.map (summandSatakePoly q v)).prod
/-- Full local inverse Satake polynomial $P_v(X, A) = \prod_{a = 1}^r P_v(X, \pi_a, t_a)$. -/
def isobaricSatakePoly {Place : Type*} (q : Place → ℝ) (v : Place)
    (A : IsobaricSum Place) : Polynomial ℂ := listSatakePoly q v A.summands
/-- Constant term $P_v(0, \pi, t) = 1$ for every shifted summand. -/
@[scoped simp] theorem eval_zero_summand_satake {Place : Type*} (q : Place → ℝ) (v : Place)
    (u : IsobaricPiece Place) : Polynomial.eval 0 (summandSatakePoly q v u) = 1 := by
  simp [summandSatakePoly, Polynomial.eval_list_prod, Function.comp_def]
/-- Constant term $P_v(0, us) = 1$ for every list of shifted summands. -/
@[scoped simp] theorem eval_zero_list_satake {Place : Type*} (q : Place → ℝ) (v : Place)
    (us : List (IsobaricPiece Place)) : Polynomial.eval 0 (listSatakePoly q v us) = 1 := by
  simp [listSatakePoly, Polynomial.eval_list_prod, Function.comp_def]
/-- Constant term $P_v(0, A) = 1$ for every general real-shifted isobaric sum. -/
@[scoped simp] theorem eval_zero_isobaric_satake {Place : Type*} (q : Place → ℝ) (v : Place)
    (A : IsobaricSum Place) : Polynomial.eval 0 (isobaricSatakePoly q v A) = 1 :=
  eval_zero_list_satake q v A.summands
/-- Every summand Satake polynomial $P_v(X, \pi, t)$ is nonzero in $\mathbb{C}[X]$. -/
theorem summand_satake_poly_ne_zero {Place : Type*} (q : Place → ℝ) (v : Place)
    (u : IsobaricPiece Place) : summandSatakePoly q v u ≠ 0 :=
  fun h0 => by simpa using congrArg (Polynomial.eval 0) h0
/-- Every isobaric Satake polynomial $P_v(X, A)$ is nonzero in $\mathbb{C}[X]$. -/
theorem isobaric_satake_poly_ne_zero {Place : Type*} (q : Place → ℝ) (v : Place)
    (A : IsobaricSum Place) : isobaricSatakePoly q v A ≠ 0 :=
  fun h0 => by simpa using congrArg (Polynomial.eval 0) h0
/-- Non-vanishing of $P_v(z, u) \neq 0$ on the open spectral polydisk. -/
theorem eval_summand_satake_ne_zero {Place : Type*} (q : Place → ℝ) (v : Place)
    (u : IsobaricPiece Place) {z : ℂ}
    (hz : ∀ α ∈ u.cusp.satake v, ‖shiftedEigen (q v) u.shift α * z‖ < 1) :
    Polynomial.eval z (summandSatakePoly q v u) ≠ 0 := by
  rw [summandSatakePoly, Polynomial.eval_list_prod]
  refine List.prod_ne_zero (fun h0 => ?_)
  rcases List.mem_map.mp h0 with ⟨p, hp, hp0⟩
  rcases List.mem_map.mp hp with ⟨α, hα, rfl⟩
  have hlt : ‖shiftedEigen (q v) u.shift α * z‖ < 1 := hz α hα
  have h1 : 1 - shiftedEigen (q v) u.shift α * z = 0 := by simpa using hp0
  rw [(sub_eq_zero.mp h1).symm, norm_one] at hlt
  exact lt_irrefl (1 : ℝ) hlt
/-- Permutation invariance of `listSatakePoly` in $\mathbb{C}[X]$. -/
theorem list_satake_poly_perm {Place : Type*} (q : Place → ℝ) (v : Place)
    {us₁ us₂ : List (IsobaricPiece Place)} (hp : List.Perm us₁ us₂) :
    listSatakePoly q v us₁ = listSatakePoly q v us₂ :=
  (hp.map (summandSatakePoly q v)).prod_eq
/-- Multiplicative peeling factorization in $\mathbb{C}[X]$ under `List.erase`. -/
theorem list_satake_poly_erase {Place : Type*} (q : Place → ℝ) (v : Place)
    {us : List (IsobaricPiece Place)} {u₀ : IsobaricPiece Place} (hu : u₀ ∈ us) :
    summandSatakePoly q v u₀ * listSatakePoly q v (us.erase u₀) = listSatakePoly q v us := by
  simpa [listSatakePoly] using list_satake_poly_perm q v (List.perm_cons_erase hu).symm
/-- Pointwise agreement of local inverse Satake polynomials outside $S$. -/
def SatakeMatchOutside {Place : Type*} (S : Set Place) (q : Place → ℝ)
    (A₁ A₂ : IsobaricSum Place) : Prop :=
  ∀ v, v ∉ S → isobaricSatakePoly q v A₁ = isobaricSatakePoly q v A₂
/-- Peeling cancellation in $\mathbb{C}[X]$ via `mul_left_cancel₀`. -/
theorem satake_match_outside_peel {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {A₁ A₂ : IsobaricSum Place} (hm : SatakeMatchOutside S q A₁ A₂)
    {u₀ : IsobaricPiece Place} (hu₁ : u₀ ∈ A₁.summands) (hu₂ : u₀ ∈ A₂.summands) :
    SatakeMatchOutside S q (peelSummand A₁ u₀) (peelSummand A₂ u₀) := fun v hv => by
  apply mul_left_cancel₀ (summand_satake_poly_ne_zero q v u₀)
  change summandSatakePoly q v u₀ * listSatakePoly q v (A₁.summands.erase u₀) =
    summandSatakePoly q v u₀ * listSatakePoly q v (A₂.summands.erase u₀)
  rw [list_satake_poly_erase q v hu₁, list_satake_poly_erase q v hu₂]
  exact hm v hv
private theorem nat_degree_prod_nonzero : ∀ (ps : List (Polynomial ℂ)),
    (∀ p ∈ ps, p ≠ 0) → ps.prod.natDegree = (ps.map Polynomial.natDegree).sum
  | [], _ => by simp
  | p :: ps, hnz => by
      have hp : p ≠ 0 := hnz p List.mem_cons_self
      have hps_mem : ∀ r ∈ ps, r ≠ 0 := fun r hr => hnz r (List.mem_cons_of_mem p hr)
      rw [List.prod_cons, Polynomial.natDegree_mul hp (List.prod_ne_zero (fun h0 =>
        hps_mem 0 h0 rfl)), nat_degree_prod_nonzero ps hps_mem, List.map_cons, List.sum_cons]
/-- Exact degree $\deg P_v(X, u) = d_u$ at every unramified place $v \notin S$. -/
theorem nat_degree_summand_satake {Place : Type*} {S : Set Place} (q : Place → ℝ)
    {v : Place} (hv : v ∉ S) {u : IsobaricPiece Place} (hu : AdmissiblePiece S u.cusp) :
    (summandSatakePoly q v u).natDegree = u.cusp.rank := by
  have hnz : ∀ p ∈ (u.cusp.satake v).map
      (fun α => linearSatakePoly (shiftedEigen (q v) u.shift α)), p ≠ 0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨α, -, rfl⟩
    exact linear_satake_ne_zero (shiftedEigen (q v) u.shift α)
  rw [summandSatakePoly, nat_degree_prod_nonzero _ hnz, List.map_map]
  have hones : List.map (Polynomial.natDegree ∘ fun α =>
      linearSatakePoly (shiftedEigen (q v) u.shift α)) (u.cusp.satake v) =
      List.replicate (u.cusp.satake v).length 1 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun d hd => ?_⟩
    rcases List.mem_map.mp hd with ⟨α, hα, rfl⟩
    exact nat_degree_linear_satake (shifted_eigen_ne_zero (q v) u.shift (hu.2.2 v hv α hα))
  rw [hones, List.sum_replicate, smul_eq_mul, mul_one, hu.2.1 v hv]
/-- Exact degree $\deg P_v(X, A) = n = \sum_a d_a$ at every unramified place $v \notin S$. -/
theorem nat_degree_isobaric_satake {Place : Type*} {S : Set Place} (q : Place → ℝ)
    {v : Place} (hv : v ∉ S) {A : IsobaricSum Place} (hA : AdmissibleIsobaric S A) :
    (isobaricSatakePoly q v A).natDegree = A.globalRank := by
  have hnz : ∀ p ∈ A.summands.map (summandSatakePoly q v), p ≠ 0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, -, rfl⟩
    exact summand_satake_poly_ne_zero q v u
  rw [isobaricSatakePoly, listSatakePoly, nat_degree_prod_nonzero _ hnz, List.map_map, hA.1]
  exact congrArg List.sum
    (List.map_congr_left (fun u hu => nat_degree_summand_satake q hv (hA.2 u hu)))
/-- Existence of an unramified place $v \notin S$ when `Place` is infinite and $S$ is finite. -/
theorem exists_unramified_place {Place : Type*} [Infinite Place] (S : Set Place) [Finite S] :
    ∃ v : Place, v ∉ S :=
  let ⟨v, _, hv⟩ := (Set.Infinite.sdiff Set.infinite_univ (Set.toFinite S)).nonempty
  ⟨v, hv⟩
/-- Rank conservation outside finite $S$: matching local Satake polynomials outside $S$ preserves
ambient rank, total summand rank, and emptiness of summands. -/
theorem global_rank_eq_of_satake_match {Place : Type*} [Infinite Place] {S : Set Place}
    [Finite S] {q : Place → ℝ} {A₁ A₂ : IsobaricSum Place}
    (h₁ : AdmissibleIsobaric S A₁) (h₂ : AdmissibleIsobaric S A₂)
    (hm : SatakeMatchOutside S q A₁ A₂) :
    A₁.globalRank = A₂.globalRank ∧ totalRank A₁.summands = totalRank A₂.summands ∧
      (A₁.summands = [] ↔ A₂.summands = []) := by
  rcases exists_unramified_place S with ⟨v₀, hv₀⟩
  have hrk : A₁.globalRank = A₂.globalRank := by
    rw [← nat_degree_isobaric_satake q hv₀ h₁, ← nat_degree_isobaric_satake q hv₀ h₂, hm v₀ hv₀]
  have htot : totalRank A₁.summands = totalRank A₂.summands := by rw [← h₁.1, ← h₂.1, hrk]
  have hnil : ∀ {B₁ B₂ : IsobaricSum Place}, AdmissibleIsobaric S B₂ →
      totalRank B₁.summands = totalRank B₂.summands → B₁.summands = [] → B₂.summands = [] := by
    intro B₁ B₂ hB₂ ht he₁
    cases hlist₂ : B₂.summands with
    | nil => rfl
    | cons u₂ us₂ =>
        have hpos : 1 ≤ u₂.cusp.rank := (hB₂.2 u₂ (by simp [hlist₂])).1
        rw [he₁, hlist₂, total_rank_nil, total_rank_cons] at ht
        omega
  exact ⟨hrk, htot, ⟨hnil h₂ htot, hnil h₁ htot.symm⟩⟩

/-! ### 3. Local Pair Factorization and Punctured Residue Asymptotics at Minimal Shift -/
/-- Local inverse Euler pairing factor against a contragredient probe $\widetilde{\tau}$. -/
def localPairFactor {Place : Type*} (q : Place → ℝ) (v : Place) (s : ℂ)
    (A : IsobaricSum Place) (τ : CuspidalPiece Place) : ℂ :=
  ((τ.satake v).map (fun β => Polynomial.eval (star β * Complex.exp (-s * (Real.log (q v) : ℂ)))
    (isobaricSatakePoly q v A))).prod
/-- Single-cuspidal local inverse Euler pairing factor at place $v$. -/
def cuspLocalFactor {Place : Type*} (q : Place → ℝ) (v : Place) (z : ℂ)
    (π τ : CuspidalPiece Place) : ℂ :=
  ((τ.satake v).map (fun β => ((π.satake v).map (fun α =>
    1 - α * star β * Complex.exp (-z * (Real.log (q v) : ℂ)))).prod)).prod
private theorem prod_map_comm {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℂ) :
    (xs.map (fun x => (ys.map (fun y => f x y)).prod)).prod =
      (ys.map (fun y => (xs.map (fun x => f x y)).prod)).prod := by
  induction xs with
  | nil => simp [List.prod_replicate]
  | cons x xs' ih =>
      rw [List.map_cons, List.prod_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys' ihy =>
          simp only [List.map_cons, List.prod_cons] at ihy ⊢
          rw [← ihy]
          ring
/-- Exact local factorization: evaluating `isobaricSatakePoly` at contragredient probe parameters
equals the product of shifted cuspidal local factors across all summands of $A$. -/
theorem local_pair_factor_eq_prod {Place : Type*} (q : Place → ℝ) (v : Place) (s : ℂ)
    (A : IsobaricSum Place) (τ : CuspidalPiece Place) :
    localPairFactor q v s A τ =
      (A.summands.map (fun u => cuspLocalFactor q v (s + (u.shift : ℂ)) u.cusp τ)).prod := by
  unfold localPairFactor isobaricSatakePoly listSatakePoly cuspLocalFactor
  have hstep : ∀ β : ℂ, Polynomial.eval (star β * Complex.exp (-s * (Real.log (q v) : ℂ)))
      (A.summands.map (summandSatakePoly q v)).prod =
      (A.summands.map (fun u => ((u.cusp.satake v).map (fun α => 1 - α * star β *
        Complex.exp (-(s + (u.shift : ℂ)) * (Real.log (q v) : ℂ)))).prod)).prod := fun β => by
    rw [Polynomial.eval_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left (fun u _ => ?_))
    simp only [Function.comp_apply, summandSatakePoly, Polynomial.eval_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left (fun α _ => ?_))
    simp only [Function.comp_apply, eval_linear_satake, shiftedEigen, Complex.ofReal_exp]
    push_cast
    have hexp : Complex.exp (-(u.shift : ℂ) * (Real.log (q v) : ℂ)) *
        Complex.exp (-s * (Real.log (q v) : ℂ)) =
        Complex.exp (-(s + (u.shift : ℂ)) * (Real.log (q v) : ℂ)) :=
      (Complex.exp_add _ _).symm.trans (congrArg Complex.exp (by ring))
    rw [show α * Complex.exp (-(u.shift : ℂ) * (Real.log (q v) : ℂ)) *
      (star β * Complex.exp (-s * (Real.log (q v) : ℂ))) = α * star β *
        (Complex.exp (-(u.shift : ℂ) * (Real.log (q v) : ℂ)) *
          Complex.exp (-s * (Real.log (q v) : ℂ))) by ring, hexp]
  rw [congrArg List.prod (List.map_congr_left (fun β _ => hstep β)), prod_map_comm]
/-- Agreement of local inverse Satake polynomials outside $S$ preserves `localPairFactor`. -/
theorem local_pair_factor_eq_of_satake_match {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {A₁ A₂ : IsobaricSum Place} (hm : SatakeMatchOutside S q A₁ A₂)
    {v : Place} (hv : v ∉ S) (τ : CuspidalPiece Place) (s : ℂ) :
    localPairFactor q v s A₁ τ = localPairFactor q v s A₂ τ := by
  simp only [localPairFactor, hm v hv]
/-- Global partial $L$-pairing $L^S(z, \pi \times \widetilde{\tau})$ and $z = 1$ residue map. -/
structure CuspidalPairing (Place : Type*) where
  /-- Meromorphic partial $L$-pairing $L^S(z, \pi \times \widetilde{\tau})$. -/
  cuspL : ℂ → CuspidalPiece Place → CuspidalPiece Place → ℂ
  /-- Nonzero residue at $z = 1$ of the diagonal pairing $L^S(z, \tau \times \widetilde{\tau})$. -/
  poleRes : CuspidalPiece Place → ℂ
/-- Extensionality for `CuspidalPairing` across its $L$-pairing and residue maps. -/
@[scoped ext] theorem cuspidal_pairing_ext {Place : Type*} :
    ∀ {P₁ P₂ : CuspidalPairing Place}, (∀ z π τ, P₁.cuspL z π τ = P₂.cuspL z π τ) →
      (∀ τ, P₁.poleRes τ = P₂.poleRes τ) → P₁ = P₂
  | ⟨_, _⟩, ⟨_, _⟩, hl, hr =>
      congrArg₂ CuspidalPairing.mk (funext fun z => funext fun π => funext fun τ => hl z π τ)
        (funext hr)
/-- Shifted summand partial $L$-factor $L^S(s + t, \pi \times \widetilde{\tau})$. -/
def summandPairL {Place : Type*} (P : CuspidalPairing Place) (s : ℂ)
    (u : IsobaricPiece Place) (τ : CuspidalPiece Place) : ℂ := P.cuspL (s + (u.shift : ℂ)) u.cusp τ
/-- List product of shifted partial $L$-factors across a summand list `us`. -/
def listPairL {Place : Type*} (P : CuspidalPairing Place) (s : ℂ)
    (us : List (IsobaricPiece Place)) (τ : CuspidalPiece Place) : ℂ :=
  (us.map (fun u => summandPairL P s u τ)).prod
/-- Global partial $L$-pairing $L^S(s, A \times \widetilde{\tau})$ of an isobaric sum $A$. -/
def isobaricPairL {Place : Type*} (P : CuspidalPairing Place) (s : ℂ)
    (A : IsobaricSum Place) (τ : CuspidalPiece Place) : ℂ := listPairL P s A.summands τ
/-- Normalization of `isobaricPairL` on an empty summand list. -/
@[scoped simp] theorem isobaric_pair_l_nil {Place : Type*} (P : CuspidalPairing Place) (s : ℂ)
    (τ : CuspidalPiece Place) : isobaricPairL P s ⟨0, []⟩ τ = 1 := rfl
/-- Permutation invariance of `listPairL`. -/
theorem list_pair_l_perm {Place : Type*} (P : CuspidalPairing Place) (s : ℂ)
    {us₁ us₂ : List (IsobaricPiece Place)} (hp : List.Perm us₁ us₂)
    (τ : CuspidalPiece Place) : listPairL P s us₁ τ = listPairL P s us₂ τ :=
  (hp.map (fun u => summandPairL P s u τ)).prod_eq
/-- Isobaric sum whose cuspidal constituents all belong to a unitary cuspidal spectrum $\Omega$. -/
def SpectrumIsobaric {Place : Type*} (S : Set Place) (Ω : Set (CuspidalPiece Place))
    (A : IsobaricSum Place) : Prop :=
  AdmissibleIsobaric S A ∧ ∀ u ∈ A.summands, u.cusp ∈ Ω
/-- Nonzero punctured-neighborhood limit $\lim_{z \to z_0, z \neq z_0} f(z) = c \neq 0$. -/
def NonzeroPuncturedLim (f : ℂ → ℂ) (z₀ c : ℂ) : Prop :=
  c ≠ 0 ∧ Filter.Tendsto f (nhdsWithin z₀ {z₀}ᶜ) (nhds c)
/-- Jacquet--Shalika analytic continuation, half-plane non-vanishing, off-diagonal regularity, and
diagonal simple-pole law on a unitary cuspidal spectrum $\Omega$ outside $S$. -/
def JacquetShalikaLaw {Place : Type*} (S : Set Place) (q : Place → ℝ)
    (Ω : Set (CuspidalPiece Place)) (P : CuspidalPairing Place) : Prop :=
  (∀ A₁ A₂ : IsobaricSum Place, SpectrumIsobaric S Ω A₁ → SpectrumIsobaric S Ω A₂ →
    (∀ v, v ∉ S → ∀ τ ∈ Ω, ∀ s : ℂ, localPairFactor q v s A₁ τ = localPairFactor q v s A₂ τ) →
    ∀ τ ∈ Ω, ∀ s : ℂ, isobaricPairL P s A₁ τ = isobaricPairL P s A₂ τ) ∧
  (∀ π ∈ Ω, ∀ τ ∈ Ω, ∀ z₀ : ℂ, 1 < z₀.re →
    NonzeroPuncturedLim (fun z => P.cuspL z π τ) z₀ (P.cuspL z₀ π τ)) ∧
  (∀ π ∈ Ω, ∀ τ ∈ Ω, π ≠ τ → NonzeroPuncturedLim (fun z => P.cuspL z π τ) 1 (P.cuspL 1 π τ)) ∧
  (∀ τ ∈ Ω, NonzeroPuncturedLim (fun z => (z - 1) * P.cuspL z τ τ) 1 (P.poleRes τ))
/-- Under `JacquetShalikaLaw`, matching local inverse Satake polynomials outside $S$ implies
equality of global partial $L$-pairings for every probe $\tau \in \Omega$ and $s \in \mathbb{C}$. -/
theorem isobaric_pair_l_eq_of_satake_match {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    (hm : SatakeMatchOutside S q A₁ A₂) {τ : CuspidalPiece Place} (hτ : τ ∈ Ω) (s : ℂ) :
    isobaricPairL P s A₁ τ = isobaricPairL P s A₂ τ :=
  hJS.1 A₁ A₂ h₁ h₂ (fun _ hv τ' _ s' => local_pair_factor_eq_of_satake_match hm hv τ' s') τ hτ s
/-- Complex rightmost-pole point $s_0 = 1 - t_0 \in \mathbb{C}$ associated to a real shift $t_0$. -/
def polePoint (t₀ : ℝ) : ℂ := ((1 - t₀ : ℝ) : ℂ)
private theorem tendsto_add_shift_punctured (s₀ : ℂ) (t : ℝ) :
    Filter.Tendsto (fun s : ℂ => s + (t : ℂ))
      (nhdsWithin s₀ {s₀}ᶜ) (nhdsWithin (s₀ + (t : ℂ)) {s₀ + (t : ℂ)}ᶜ) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.add continuous_const).continuousAt), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs hmem
  exact hs (add_right_cancel (Set.mem_singleton_iff.mp hmem))
/-- Punctured limit at $s_0 = 1 - t_0$ for any summand with strictly larger shift $t > t_0$. -/
theorem tendsto_summand_gt_shift {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {u : IsobaricPiece Place} (hu : u.cusp ∈ Ω)
    {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) {t₀ : ℝ} (hlt : t₀ < u.shift) :
    ∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto (fun s => summandPairL P s u τ₀)
      (nhdsWithin (polePoint t₀) {polePoint t₀}ᶜ) (nhds c) := by
  have hre : 1 < (polePoint t₀ + (u.shift : ℂ)).re := by
    simp only [polePoint, Complex.add_re, Complex.ofReal_re]
    linarith
  obtain ⟨hne, hlim⟩ := hJS.2.1 u.cusp hu τ₀ hτ (polePoint t₀ + (u.shift : ℂ)) hre
  exact ⟨P.cuspL (polePoint t₀ + (u.shift : ℂ)) u.cusp τ₀, hne,
    hlim.comp (tendsto_add_shift_punctured (polePoint t₀) u.shift)⟩
/-- Punctured limit at $s_0 = 1 - t_0$ for an equal-shift distinct-cuspidal summand. -/
theorem tendsto_summand_eq_shift_ne_cusp {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {u : IsobaricPiece Place} (hu : u.cusp ∈ Ω)
    {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) {t₀ : ℝ} (heq : u.shift = t₀)
    (hne_cusp : u.cusp ≠ τ₀) :
    ∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto (fun s => summandPairL P s u τ₀)
      (nhdsWithin (polePoint t₀) {polePoint t₀}ᶜ) (nhds c) := by
  obtain ⟨hne, hlim⟩ := hJS.2.2.1 u.cusp hu τ₀ hτ hne_cusp
  have hbase : polePoint t₀ + (u.shift : ℂ) = (1 : ℂ) := by
    simp only [heq, polePoint, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  exact ⟨P.cuspL 1 u.cusp τ₀, hne,
    hlim.comp (hbase ▸ tendsto_add_shift_punctured (polePoint t₀) u.shift)⟩
/-- Punctured simple-pole residue limit at $s_0 = 1 - t_0$ for $(\tau_0, t_0)$. -/
theorem tendsto_summand_diag_pole {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) (t₀ : ℝ) :
    NonzeroPuncturedLim (fun s => (s - polePoint t₀) * summandPairL P s ⟨τ₀, t₀⟩ τ₀)
      (polePoint t₀) (P.poleRes τ₀) := by
  obtain ⟨hres_ne, hres_lim⟩ := hJS.2.2.2 τ₀ hτ
  have hbase : polePoint t₀ + (t₀ : ℂ) = (1 : ℂ) := by
    simp only [polePoint, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  refine ⟨hres_ne,
    (hres_lim.comp (hbase ▸ tendsto_add_shift_punctured (polePoint t₀) t₀)).congr (fun s => ?_)⟩
  simp only [Function.comp_apply, summandPairL, polePoint, Complex.ofReal_sub, Complex.ofReal_one]
  ring
/-- Unified punctured pole-order asymptotic along `nhdsWithin (polePoint t₀) {polePoint t₀}ᶜ`. -/
theorem exists_punctured_pole_limit {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) (t₀ : ℝ)
    (us : List (IsobaricPiece Place)) (hΩ : ∀ u ∈ us, u.cusp ∈ Ω)
    (hge : ∀ u ∈ us, t₀ ≤ u.shift) :
    ∃ L : ℂ, L ≠ 0 ∧ Filter.Tendsto
      (fun s => (s - polePoint t₀) ^ (us.count ⟨τ₀, t₀⟩) * listPairL P s us τ₀)
      (nhdsWithin (polePoint t₀) {polePoint t₀}ᶜ) (nhds L) := by
  induction us with
  | nil => exact ⟨1, one_ne_zero, by simp [listPairL]⟩
  | cons u us' ih =>
      have huΩ : u.cusp ∈ Ω := hΩ u List.mem_cons_self
      have huge : t₀ ≤ u.shift := hge u List.mem_cons_self
      obtain ⟨L', hL'_ne, hL'_lim⟩ := ih (fun w hw => hΩ w (List.mem_cons_of_mem u hw))
        (fun w hw => hge w (List.mem_cons_of_mem u hw))
      by_cases heq_u : u = ⟨τ₀, t₀⟩
      · subst heq_u
        obtain ⟨hres_ne, hres_lim⟩ := tendsto_summand_diag_pole hJS hτ t₀
        refine ⟨P.poleRes τ₀ * L', mul_ne_zero hres_ne hL'_ne,
          (hres_lim.mul hL'_lim).congr (fun s => ?_)⟩
        simp only [List.count_cons_self, pow_succ, listPairL, List.map_cons, List.prod_cons]
        ring
      · obtain ⟨c, hc_ne, hc_lim⟩ : ∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto (fun s => summandPairL P s u τ₀)
            (nhdsWithin (polePoint t₀) {polePoint t₀}ᶜ) (nhds c) :=
          (lt_or_eq_of_le huge).elim (fun hlt => tendsto_summand_gt_shift hJS huΩ hτ hlt)
            (fun heq_sh => tendsto_summand_eq_shift_ne_cusp hJS huΩ hτ heq_sh.symm
              (fun hc => heq_u (isobaric_piece_ext hc heq_sh.symm)))
        refine ⟨c * L', mul_ne_zero hc_ne hL'_ne, (hc_lim.mul hL'_lim).congr (fun s => ?_)⟩
        simp only [List.count_cons_of_ne heq_u, listPairL, List.map_cons, List.prod_cons]
        ring
private theorem tendsto_sub_pow_zero (s₀ : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun s : ℂ => (s - s₀) ^ d) (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
  have hc : Filter.Tendsto (fun s : ℂ => s - s₀) (nhds s₀) (nhds (s₀ - s₀)) :=
    (continuous_id.sub continuous_const).continuousAt
  rw [sub_self] at hc
  simpa [zero_pow (by omega : d ≠ 0)] using (tendsto_nhdsWithin_of_tendsto_nhds hc).pow d
private theorem count_le_at_lower_bound {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) (t₀ : ℝ)
    (hge₁ : ∀ u ∈ A₁.summands, t₀ ≤ u.shift) (hge₂ : ∀ u ∈ A₂.summands, t₀ ≤ u.shift)
    (hpair : ∀ s : ℂ, isobaricPairL P s A₁ τ₀ = isobaricPairL P s A₂ τ₀) :
    A₂.summands.count ⟨τ₀, t₀⟩ ≤ A₁.summands.count ⟨τ₀, t₀⟩ := by
  by_contra hnot
  obtain ⟨L₁, -, hL₁_lim⟩ := exists_punctured_pole_limit hJS hτ t₀ A₁.summands h₁.2 hge₁
  obtain ⟨L₂, hL₂_ne, hL₂_lim⟩ := exists_punctured_pole_limit hJS hτ t₀ A₂.summands h₂.2 hge₂
  have hprod0 := (tendsto_sub_pow_zero (polePoint t₀) (by omega :
    1 ≤ A₂.summands.count ⟨τ₀, t₀⟩ - A₁.summands.count ⟨τ₀, t₀⟩)).mul hL₁_lim
  rw [zero_mul] at hprod0
  refine hL₂_ne (tendsto_nhds_unique hL₂_lim (hprod0.congr (fun s => ?_)))
  have hp : listPairL P s A₁.summands τ₀ = listPairL P s A₂.summands τ₀ := hpair s
  rw [hp, ← mul_assoc, ← pow_add, show A₂.summands.count ⟨τ₀, t₀⟩ - A₁.summands.count ⟨τ₀, t₀⟩ +
    A₁.summands.count ⟨τ₀, t₀⟩ = A₂.summands.count ⟨τ₀, t₀⟩ by omega]
/-- Multiplicity uniqueness at any lower-bound shift $t_0$. -/
theorem count_eq_at_lower_bound_shift {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω) (t₀ : ℝ)
    (hge₁ : ∀ u ∈ A₁.summands, t₀ ≤ u.shift) (hge₂ : ∀ u ∈ A₂.summands, t₀ ≤ u.shift)
    (hpair : ∀ s : ℂ, isobaricPairL P s A₁ τ₀ = isobaricPairL P s A₂ τ₀) :
    A₁.summands.count ⟨τ₀, t₀⟩ = A₂.summands.count ⟨τ₀, t₀⟩ :=
  le_antisymm (count_le_at_lower_bound hJS h₂ h₁ hτ t₀ hge₂ hge₁ (fun s => (hpair s).symm))
    (count_le_at_lower_bound hJS h₁ h₂ hτ t₀ hge₁ hge₂ hpair)

/-! ### 4. Extremal Shifts and Joint Minimal-Shift Common Summand Existence -/
/-- Minimal real shift across a summand list (`0` on `[]`). -/
def listMinShift {Place : Type*} : List (IsobaricPiece Place) → ℝ
  | [] => 0
  | u :: us => us.foldl (fun acc w => min acc w.shift) u.shift
/-- Singleton evaluation of `listMinShift`. -/
@[scoped simp] theorem list_min_shift_singleton {Place : Type*} (u : IsobaricPiece Place) :
    listMinShift [u] = u.shift := rfl
/-- Maximal real shift across a summand list (`0` on `[]`). -/
def listMaxShift {Place : Type*} : List (IsobaricPiece Place) → ℝ
  | [] => 0
  | u :: us => us.foldl (fun acc w => max acc w.shift) u.shift
/-- Singleton evaluation of `listMaxShift`. -/
@[scoped simp] theorem list_max_shift_singleton {Place : Type*} (u : IsobaricPiece Place) :
    listMaxShift [u] = u.shift := rfl
/-- Minimal real shift $t_{\min}(A)$ of an isobaric representation $A$. -/
def lowestShift {Place : Type*} (A : IsobaricSum Place) : ℝ := listMinShift A.summands
/-- Maximal real shift $t_{\max}(A)$ of an isobaric representation $A$. -/
def maximalShift {Place : Type*} (A : IsobaricSum Place) : ℝ := listMaxShift A.summands
/-- Agreement of both minimal and maximal real shifts between two isobaric representations. -/
def SameExtremalShifts {Place : Type*} (A₁ A₂ : IsobaricSum Place) : Prop :=
  lowestShift A₁ = lowestShift A₂ ∧ maximalShift A₁ = maximalShift A₂
private theorem foldl_min_bounds {Place : Type*} :
    ∀ (us : List (IsobaricPiece Place)) (init : ℝ),
      us.foldl (fun acc w => min acc w.shift) init ≤ init ∧
      (∀ w ∈ us, us.foldl (fun acc w => min acc w.shift) init ≤ w.shift) ∧
      (us.foldl (fun acc w => min acc w.shift) init = init ∨
        ∃ w ∈ us, us.foldl (fun acc w => min acc w.shift) init = w.shift)
  | [], _ => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
  | u :: us, init => by
      obtain ⟨hle_i, hle_m, hatt⟩ := foldl_min_bounds us (min init u.shift)
      refine ⟨le_trans hle_i (min_le_left init u.shift), fun w hw =>
        (List.mem_cons.mp hw).elim (fun h => le_trans hle_i (le_trans (min_le_right init u.shift)
          (le_of_eq (congrArg IsobaricPiece.shift h.symm)))) (hle_m w), ?_⟩
      exact hatt.elim (fun hmin => (min_choice init u.shift).elim (fun hi => Or.inl (hmin.trans hi))
        (fun hu => Or.inr ⟨u, List.mem_cons_self, hmin.trans hu⟩))
        (fun ⟨w, hw, heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem u hw, heq⟩)
private theorem foldl_max_bounds {Place : Type*} :
    ∀ (us : List (IsobaricPiece Place)) (init : ℝ),
      init ≤ us.foldl (fun acc w => max acc w.shift) init ∧
      (∀ w ∈ us, w.shift ≤ us.foldl (fun acc w => max acc w.shift) init) ∧
      (us.foldl (fun acc w => max acc w.shift) init = init ∨
        ∃ w ∈ us, us.foldl (fun acc w => max acc w.shift) init = w.shift)
  | [], _ => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
  | u :: us, init => by
      obtain ⟨hge_i, hge_m, hatt⟩ := foldl_max_bounds us (max init u.shift)
      refine ⟨le_trans (le_max_left init u.shift) hge_i, fun w hw =>
        (List.mem_cons.mp hw).elim (fun h => le_trans (le_of_eq (congrArg IsobaricPiece.shift h))
          (le_trans (le_max_right init u.shift) hge_i)) (hge_m w), ?_⟩
      exact hatt.elim (fun hmax => (max_choice init u.shift).elim (fun hi => Or.inl (hmax.trans hi))
        (fun hu => Or.inr ⟨u, List.mem_cons_self, hmax.trans hu⟩))
        (fun ⟨w, hw, heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem u hw, heq⟩)
/-- Every summand of $A$ has shift between `lowestShift A` and `maximalShift A`. -/
theorem shift_bounds_of_mem {Place : Type*} {A : IsobaricSum Place} {u : IsobaricPiece Place}
    (hu : u ∈ A.summands) : lowestShift A ≤ u.shift ∧ u.shift ≤ maximalShift A := by
  unfold lowestShift maximalShift listMinShift listMaxShift
  cases hlist : A.summands with
  | nil => exact False.elim (List.not_mem_nil (hlist ▸ hu))
  | cons u₀ us =>
      obtain ⟨hmin_i, hmin_m, -⟩ := foldl_min_bounds us u₀.shift
      obtain ⟨hmax_i, hmax_m, -⟩ := foldl_max_bounds us u₀.shift
      rcases List.mem_cons.mp (hlist ▸ hu) with rfl | hu'
      · exact ⟨hmin_i, hmax_i⟩
      · exact ⟨hmin_m u hu', hmax_m u hu'⟩
/-- Every nonempty isobaric sum attains both `lowestShift` and `maximalShift`. -/
theorem exists_minimal_and_maximal_summand {Place : Type*} {A : IsobaricSum Place}
    (hne : A.summands ≠ []) :
    (∃ umin ∈ A.summands, umin.shift = lowestShift A) ∧
    (∃ umax ∈ A.summands, umax.shift = maximalShift A) := by
  unfold lowestShift maximalShift listMinShift listMaxShift
  cases hlist : A.summands with
  | nil => exact False.elim (hne hlist)
  | cons u₀ us =>
      obtain ⟨-, -, hatt_min⟩ := foldl_min_bounds us u₀.shift
      obtain ⟨-, -, hatt_max⟩ := foldl_max_bounds us u₀.shift
      exact ⟨hatt_min.elim (fun hi => ⟨u₀, List.mem_cons_self, hi.symm⟩)
        (fun ⟨w, hw, heq⟩ => ⟨w, List.mem_cons_of_mem u₀ hw, heq.symm⟩),
        hatt_max.elim (fun hi => ⟨u₀, List.mem_cons_self, hi.symm⟩)
          (fun ⟨w, hw, heq⟩ => ⟨w, List.mem_cons_of_mem u₀ hw, heq.symm⟩)⟩
/-- Permutation invariance of `lowestShift` and `maximalShift`. -/
theorem extremal_shifts_eq_of_perm {Place : Type*} {A₁ A₂ : IsobaricSum Place}
    (hp : List.Perm A₁.summands A₂.summands) : SameExtremalShifts A₁ A₂ := by
  by_cases hnil : A₁.summands = []
  · have hnil₂ : A₂.summands = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [hnil] using hp.length_eq.symm)
    simp [SameExtremalShifts, lowestShift, maximalShift, listMinShift, listMaxShift, hnil, hnil₂]
  · have hnil₂ : A₂.summands ≠ [] := fun h0 =>
      hnil (List.eq_nil_of_length_eq_zero (by simpa [h0] using hp.length_eq))
    obtain ⟨⟨u₁, hu₁, heq₁⟩, ⟨v₁, hv₁, hmax₁⟩⟩ := exists_minimal_and_maximal_summand hnil
    obtain ⟨⟨u₂, hu₂, heq₂⟩, ⟨v₂, hv₂, hmax₂⟩⟩ := exists_minimal_and_maximal_summand hnil₂
    exact ⟨le_antisymm (heq₂ ▸ (shift_bounds_of_mem (hp.symm.subset hu₂)).1)
      (heq₁ ▸ (shift_bounds_of_mem (hp.subset hu₁)).1),
      le_antisymm (hmax₁ ▸ (shift_bounds_of_mem (hp.subset hv₁)).2)
        (hmax₂ ▸ (shift_bounds_of_mem (hp.symm.subset hv₂)).2)⟩
private theorem minimal_shift_le_outside {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    (hne₁ : A₁.summands ≠ []) (hm : SatakeMatchOutside S q A₁ A₂) :
    lowestShift A₂ ≤ lowestShift A₁ := by
  by_contra hnot
  let t₀ : ℝ := min (lowestShift A₁) (lowestShift A₂)
  obtain ⟨⟨u₁, hu₁, hsh₁⟩, -⟩ := exists_minimal_and_maximal_summand hne₁
  have ht₀ : t₀ = lowestShift A₁ := min_eq_left (le_of_lt (not_le.mp hnot))
  have hu₁' : ⟨u₁.cusp, t₀⟩ ∈ A₁.summands := by
    rwa [isobaric_piece_ext (u₁ := ⟨u₁.cusp, t₀⟩) (u₂ := u₁) rfl (ht₀.trans hsh₁.symm)]
  have hcnt_eq := count_eq_at_lower_bound_shift hJS h₁ h₂ (h₁.2 u₁ hu₁) t₀
    (fun _ hu => le_trans (min_le_left _ _) (shift_bounds_of_mem hu).1)
    (fun _ hu => le_trans (min_le_right _ _) (shift_bounds_of_mem hu).1)
    (fun s => isobaric_pair_l_eq_of_satake_match hJS h₁ h₂ hm (h₁.2 u₁ hu₁) s)
  have hpos₁ : 0 < A₁.summands.count ⟨u₁.cusp, t₀⟩ := List.count_pos_iff.mpr hu₁'
  rw [hcnt_eq] at hpos₁
  linarith [(shift_bounds_of_mem (List.count_pos_iff.mp hpos₁)).1]
/-- Joint minimal-shift equality and common summand existence outside finite $S$. -/
theorem minimal_shift_and_count_eq_outside {Place : Type*} {S : Set Place} {q : Place → ℝ}
    {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    (hne₁ : A₁.summands ≠ []) (hne₂ : A₂.summands ≠ [])
    (hm : SatakeMatchOutside S q A₁ A₂) :
    lowestShift A₁ = lowestShift A₂ ∧
    (∀ τ₀ : CuspidalPiece Place, ⟨τ₀, lowestShift A₁⟩ ∈ A₁.summands →
      ⟨τ₀, lowestShift A₁⟩ ∈ A₂.summands ∧
      A₁.summands.count ⟨τ₀, lowestShift A₁⟩ = A₂.summands.count ⟨τ₀, lowestShift A₁⟩) := by
  have hmin_eq : lowestShift A₁ = lowestShift A₂ :=
    le_antisymm (minimal_shift_le_outside hJS h₂ h₁ hne₂ (fun v hv => (hm v hv).symm))
      (minimal_shift_le_outside hJS h₁ h₂ hne₁ hm)
  refine ⟨hmin_eq, fun τ₀ hmem₁ => ?_⟩
  have hcnt := count_eq_at_lower_bound_shift hJS h₁ h₂ (h₁.2 ⟨τ₀, lowestShift A₁⟩ hmem₁)
    (lowestShift A₁) (fun _ hu => (shift_bounds_of_mem hu).1)
    (fun _ hu => hmin_eq ▸ (shift_bounds_of_mem hu).1)
    (fun s => isobaric_pair_l_eq_of_satake_match hJS h₁ h₂ hm (h₁.2 _ hmem₁) s)
  have hpos : 0 < A₁.summands.count ⟨τ₀, lowestShift A₁⟩ := List.count_pos_iff.mpr hmem₁
  rw [hcnt] at hpos
  exact ⟨List.count_pos_iff.mp hpos, hcnt⟩

/-! ### 5. Main Strong-Induction Uniqueness Theorem and Unitary / Speh Corollaries -/
/-- Global equivalence of two real-shifted isobaric representations. -/
def IsobaricEquiv {Place : Type*} (P : CuspidalPairing Place) (A₁ A₂ : IsobaricSum Place) : Prop :=
  Multiset.ofList A₁.summands = Multiset.ofList A₂.summands ∧
  A₁.globalRank = A₂.globalRank ∧ SameExtremalShifts A₁ A₂ ∧
  (∀ τ : CuspidalPiece Place, ∀ s : ℂ, isobaricPairL P s A₁ τ = isobaricPairL P s A₂ τ)
private theorem perm_of_satake_match_aux {Place : Type*} [Infinite Place] {S : Set Place}
    [Finite S] {q : Place → ℝ} {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) :
    ∀ (k : ℕ) (A₁ A₂ : IsobaricSum Place), A₁.summands.length = k →
      SpectrumIsobaric S Ω A₁ → SpectrumIsobaric S Ω A₂ →
      SatakeMatchOutside S q A₁ A₂ → List.Perm A₁.summands A₂.summands
  | 0, A₁, A₂, hk, h₁, h₂, hm => by
      have hnil₁ : A₁.summands = [] := List.eq_nil_of_length_eq_zero hk
      rw [hnil₁, (global_rank_eq_of_satake_match h₁.1 h₂.1 hm).2.2.mp hnil₁]
  | k + 1, A₁, A₂, hk, h₁, h₂, hm => by
      have hne₁ : A₁.summands ≠ [] := fun hnil => by simp [hnil] at hk
      have hne₂ : A₂.summands ≠ [] := fun hnil₂ =>
        hne₁ ((global_rank_eq_of_satake_match h₁.1 h₂.1 hm).2.2.mpr hnil₂)
      obtain ⟨⟨u₁, hu₁, hsh₁⟩, -⟩ := exists_minimal_and_maximal_summand hne₁
      let u₀ : IsobaricPiece Place := ⟨u₁.cusp, lowestShift A₁⟩
      have hu₀_mem₁ : u₀ ∈ A₁.summands := by
        rwa [isobaric_piece_ext (u₁ := u₀) (u₂ := u₁) rfl hsh₁.symm]
      obtain ⟨hu₀_mem₂, -⟩ :=
        (minimal_shift_and_count_eq_outside hJS h₁ h₂ hne₁ hne₂ hm).2 u₁.cusp hu₀_mem₁
      obtain ⟨hadm_peel₁, hlen_peel₁, -⟩ := admissible_peel_summand h₁.1 hu₀_mem₁
      obtain ⟨hadm_peel₂, -, -⟩ := admissible_peel_summand h₂.1 hu₀_mem₂
      have hperm_peel := perm_of_satake_match_aux hJS k (peelSummand A₁ u₀) (peelSummand A₂ u₀)
        (by omega) ⟨hadm_peel₁, fun w hw => h₁.2 w (List.mem_of_mem_erase hw)⟩
        ⟨hadm_peel₂, fun w hw => h₂.2 w (List.mem_of_mem_erase hw)⟩
        (satake_match_outside_peel hm hu₀_mem₁ hu₀_mem₂)
      exact (List.perm_cons_erase hu₀_mem₁).trans
        ((hperm_peel.cons u₀).trans (List.perm_cons_erase hu₀_mem₂).symm)
/-- **Main Theorem (Jacquet--Shalika / Arthur--Clozel General Real-Shifted Isobaric Uniqueness)**:
any two valid real-shifted isobaric representations $A_1, A_2$ matching outside a finite set $S$
have identical shifted cuspidal summand multisets and full `IsobaricEquiv`. -/
theorem isobaric_multiset_eq_of_satake_eq_outside {Place : Type*} [Infinite Place]
    {S : Set Place} [Finite S] {q : Place → ℝ} {Ω : Set (CuspidalPiece Place)}
    {P : CuspidalPairing Place} (hJS : JacquetShalikaLaw S q Ω P)
    {A₁ A₂ : IsobaricSum Place} (h₁ : SpectrumIsobaric S Ω A₁)
    (h₂ : SpectrumIsobaric S Ω A₂) (hm : SatakeMatchOutside S q A₁ A₂) :
    List.Perm A₁.summands A₂.summands ∧
    Multiset.ofList A₁.summands = Multiset.ofList A₂.summands ∧
    A₁.summands.length = A₂.summands.length ∧ IsobaricEquiv P A₁ A₂ := by
  have hperm := perm_of_satake_match_aux hJS A₁.summands.length A₁ A₂ rfl h₁ h₂ hm
  have hmult : Multiset.ofList A₁.summands = Multiset.ofList A₂.summands :=
    Multiset.coe_eq_coe.mpr hperm
  exact ⟨hperm, hmult, hperm.length_eq, ⟨hmult, h₁.1.1.trans ((total_rank_perm hperm).trans
    h₂.1.1.symm), extremal_shifts_eq_of_perm hperm, fun τ s => list_pair_l_perm P s hperm τ⟩⟩
/-- Purely unitary isobaric condition ($t_a = 0$ for every summand). -/
def UnitaryIsobaric {Place : Type*} (A : IsobaricSum Place) : Prop :=
  ∀ u ∈ A.summands, u.shift = 0
/-- Canonical constructor assembling a list of unitary cuspidal pieces at zero shift. -/
def mkUnitaryIsobaric {Place : Type*} (pieces : List (CuspidalPiece Place)) :
    IsobaricSum Place := ⟨(pieces.map CuspidalPiece.rank).sum, pieces.map (fun π => ⟨π, 0⟩)⟩
/-- Unitarity and rank-sum compatibility of `mkUnitaryIsobaric`. -/
theorem unitary_mk_unitary_isobaric {Place : Type*} (pieces : List (CuspidalPiece Place)) :
    UnitaryIsobaric (mkUnitaryIsobaric pieces) ∧
      (mkUnitaryIsobaric pieces).globalRank = totalRank (mkUnitaryIsobaric pieces).summands := by
  refine ⟨fun u hu => ?_, by simp [mkUnitaryIsobaric, totalRank, Function.comp_def]⟩
  rcases List.mem_map.mp hu with ⟨_, -, rfl⟩
  rfl
/-- Unitary Isobaric Corollary: unitary isobaric sums matching outside finite $S$ share identical
cuspidal multisets and vanishing extremal shifts. -/
theorem unitary_isobaric_unique_outside {Place : Type*} [Infinite Place] {S : Set Place}
    [Finite S] {q : Place → ℝ} {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A₁ A₂ : IsobaricSum Place}
    (h₁ : SpectrumIsobaric S Ω A₁) (h₂ : SpectrumIsobaric S Ω A₂)
    (hu₁ : UnitaryIsobaric A₁) (hm : SatakeMatchOutside S q A₁ A₂) :
    Multiset.ofList (A₁.summands.map IsobaricPiece.cusp) =
      Multiset.ofList (A₂.summands.map IsobaricPiece.cusp) ∧
    UnitaryIsobaric A₂ ∧ lowestShift A₁ = 0 ∧ maximalShift A₂ = 0 := by
  obtain ⟨hperm, -, -, ⟨-, -, ⟨-, hmax_eq⟩, -⟩⟩ :=
    isobaric_multiset_eq_of_satake_eq_outside hJS h₁ h₂ hm
  have hmin₀ : lowestShift A₁ = 0 := by
    by_cases hne : A₁.summands = []
    · simp [lowestShift, listMinShift, hne]
    · obtain ⟨⟨u, hu, hsh⟩, -⟩ := exists_minimal_and_maximal_summand hne
      rw [← hsh, hu₁ u hu]
  have hmax₀ : maximalShift A₂ = 0 := by
    rw [← hmax_eq]
    by_cases hne : A₁.summands = []
    · simp [maximalShift, listMaxShift, hne]
    · obtain ⟨-, ⟨u, hu, hsh⟩⟩ := exists_minimal_and_maximal_summand hne
      rw [← hsh, hu₁ u hu]
  exact ⟨Multiset.coe_eq_coe.mpr (hperm.map IsobaricPiece.cusp),
    fun u hu => hu₁ u (hperm.symm.subset hu), hmin₀, hmax₀⟩
/-- Shift-negation symmetry sending $(\pi_a, t_a) \mapsto (\pi_a, -t_a)$ at the multiset level. -/
def ShiftSymmetric {Place : Type*} (A : IsobaricSum Place) : Prop :=
  Multiset.ofList (A.summands.map (fun u => (⟨u.cusp, -u.shift⟩ : IsobaricPiece Place))) =
    Multiset.ofList A.summands
/-- Individual Mœglin--Waldspurger Speh shift $(k - 1)/2 - j \in \mathbb{R}$ for $0 \le j < k$. -/
def spehShift (k j : ℕ) : ℝ := ((k : ℝ) - 1) / 2 - (j : ℝ)
/-- Reflection anti-symmetry $\mathrm{spehShift}(k, k - 1 - j) = -\mathrm{spehShift}(k, j)$. -/
theorem speh_shift_reflect {k j : ℕ} (hj : j < k) :
    spehShift k (k - 1 - j) = -spehShift k j := by
  unfold spehShift
  rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring
/-- Shifted summand string of $\mathrm{Speh}(\pi, k)$ with shifts $(k - 1)/2 - j$. -/
def spehSummands {Place : Type*} (π : CuspidalPiece Place) (k : ℕ) :
    List (IsobaricPiece Place) := (List.range k).map (fun j => ⟨π, spehShift k j⟩)
/-- Exact length of `spehSummands π k`. -/
@[scoped simp] theorem speh_summands_length {Place : Type*} (π : CuspidalPiece Place) (k : ℕ) :
    (spehSummands π k).length = k := by simp [spehSummands]
/-- Isobaric sum associated to Mœglin--Waldspurger's residual Speh representation. -/
def spehIsobaric {Place : Type*} (π : CuspidalPiece Place) (k : ℕ) : IsobaricSum Place :=
  ⟨k * π.rank, spehSummands π k⟩
/-- Every Speh isobaric representation built from an admissible constituent in $\Omega$ is
`SpectrumIsobaric`, `ShiftSymmetric`, and realizes extremal shifts $\mp (k - 1)/2$ for $k \ge 1$. -/
theorem speh_isobaric_properties {Place : Type*} {S : Set Place}
    {Ω : Set (CuspidalPiece Place)} {π : CuspidalPiece Place}
    (hπ : AdmissiblePiece S π) (hΩ : π ∈ Ω) {k : ℕ} (hk : 1 ≤ k) :
    SpectrumIsobaric S Ω (spehIsobaric π k) ∧ ShiftSymmetric (spehIsobaric π k) ∧
    lowestShift (spehIsobaric π k) = -(((k : ℝ) - 1) / 2) ∧
    maximalShift (spehIsobaric π k) = ((k : ℝ) - 1) / 2 := by
  have htot : totalRank (spehSummands π k) = k * π.rank := by
    rw [totalRank, spehSummands, List.map_map]
    have hrep : List.map ((fun u : IsobaricPiece Place => u.cusp.rank) ∘
        fun j => (⟨π, spehShift k j⟩ : IsobaricPiece Place)) (List.range k) =
        List.replicate k π.rank := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun d hd => ?_⟩
      rcases List.mem_map.mp hd with ⟨_, -, rfl⟩
      rfl
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hspec : SpectrumIsobaric S Ω (spehIsobaric π k) := by
    refine ⟨⟨htot.symm, fun u hu => ?_⟩, fun u hu => ?_⟩
    · rcases List.mem_map.mp hu with ⟨_, -, rfl⟩
      exact hπ
    · rcases List.mem_map.mp hu with ⟨_, -, rfl⟩
      exact hΩ
  have hsymm : ShiftSymmetric (spehIsobaric π k) := by
    unfold ShiftSymmetric spehIsobaric spehSummands
    dsimp only
    rw [List.map_map]
    have hrev_eq : List.map ((fun u : IsobaricPiece Place => (⟨u.cusp, -u.shift⟩ :
        IsobaricPiece Place)) ∘ fun j => ⟨π, spehShift k j⟩) (List.range k) =
        ((List.range k).reverse).map (fun j => (⟨π, spehShift k j⟩ : IsobaricPiece Place)) := by
      apply List.ext_getElem (by simp) (fun i hi₁ _ => ?_)
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.length_range, Function.comp_apply]
      exact isobaric_piece_ext rfl (speh_shift_reflect (by simpa using hi₁)).symm
    rw [hrev_eq]
    exact Multiset.coe_eq_coe.mpr ((List.reverse_perm (List.range k)).map _)
  have hne : (spehIsobaric π k).summands ≠ [] := fun hnil => by
    have hl : k = 0 := by simpa [spehIsobaric] using congrArg List.length hnil
    omega
  have hmin : lowestShift (spehIsobaric π k) = -(((k : ℝ) - 1) / 2) := by
    apply le_antisymm
    · have hmem_min : (⟨π, spehShift k (k - 1)⟩ : IsobaricPiece Place) ∈
          (spehIsobaric π k).summands :=
        List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (Nat.sub_lt hk Nat.zero_lt_one), rfl⟩
      have hval : spehShift k (k - 1) = -(((k : ℝ) - 1) / 2) := by
        rw [spehShift, Nat.cast_sub hk, Nat.cast_one]
        ring
      exact hval ▸ (shift_bounds_of_mem (A := spehIsobaric π k) hmem_min).1
    · obtain ⟨⟨u, hu, hsh⟩, -⟩ := exists_minimal_and_maximal_summand hne
      rw [← hsh]
      rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (List.mem_range.mp hj)
      push_cast at hcast
      linarith [show spehShift k j = ((k : ℝ) - 1) / 2 - (j : ℝ) from rfl]
  have hmax : maximalShift (spehIsobaric π k) = ((k : ℝ) - 1) / 2 := by
    apply le_antisymm
    · obtain ⟨-, ⟨u, hu, hsh⟩⟩ := exists_minimal_and_maximal_summand hne
      rw [← hsh]
      rcases List.mem_map.mp hu with ⟨j, -, rfl⟩
      linarith [Nat.cast_nonneg (α := ℝ) j,
        show spehShift k j = ((k : ℝ) - 1) / 2 - (j : ℝ) from rfl]
    · have hmem_max : (⟨π, spehShift k 0⟩ : IsobaricPiece Place) ∈
          (spehIsobaric π k).summands := List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩
      have hval : spehShift k 0 = ((k : ℝ) - 1) / 2 := by simp [spehShift]
      exact hval ▸ (shift_bounds_of_mem (A := spehIsobaric π k) hmem_max).2
  exact ⟨hspec, hsymm, hmin, hmax⟩
/-- Speh-String Uniqueness Corollary: matching Speh representations outside finite $S$ have equal
cuspidal constituent and string length ($\pi_1 = \pi_2$ and $k_1 = k_2$). -/
theorem speh_unique_of_satake_eq_outside {Place : Type*} [Infinite Place] {S : Set Place}
    [Finite S] {q : Place → ℝ} {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {π₁ π₂ : CuspidalPiece Place}
    (hπ₁ : AdmissiblePiece S π₁) (hπ₂ : AdmissiblePiece S π₂)
    (hΩ₁ : π₁ ∈ Ω) (hΩ₂ : π₂ ∈ Ω) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hm : SatakeMatchOutside S q (spehIsobaric π₁ k₁) (spehIsobaric π₂ k₂)) :
    π₁ = π₂ ∧ k₁ = k₂ := by
  have hspec₁ := (speh_isobaric_properties hπ₁ hΩ₁ hk₁).1
  have hk₂ : 1 ≤ k₂ := by
    by_contra hk0
    have hz : k₂ = 0 := by omega
    subst hz
    have hadm₀ : AdmissibleIsobaric S (spehIsobaric π₂ 0) :=
      ⟨by simp [spehIsobaric, spehSummands, totalRank], by simp [spehIsobaric, spehSummands]⟩
    have hrk := (global_rank_eq_of_satake_match hspec₁.1 hadm₀ hm).1
    simp only [spehIsobaric, zero_mul] at hrk
    have hpos : 1 ≤ k₁ * π₁.rank := Nat.mul_pos hk₁ hπ₁.1
    omega
  obtain ⟨hperm, -, hlen, -⟩ :=
    isobaric_multiset_eq_of_satake_eq_outside hJS hspec₁ (speh_isobaric_properties hπ₂ hΩ₂ hk₂).1 hm
  rcases List.mem_map.mp (hperm.subset (List.mem_map.mpr ⟨0, List.mem_range.mpr hk₁, rfl⟩)) with
    ⟨_, -, hj_eq⟩
  exact ⟨(IsobaricPiece.mk.inj hj_eq).1.symm, by simpa [spehIsobaric] using hlen⟩

/-! ### 6. Cross-Module Minimal-Shift Detector and Finite-Set Pole Stripping Bridge -/
/-- Projection from `IsobaricPiece Place` to `ShiftedSummand` carrying cuspidal piece, cuspidal
rank, and real shift. -/
def toDetectorSummand {Place : Type*} (u : IsobaricPiece Place) :
    MinimalShiftDetector.ShiftedSummand (CuspidalPiece Place) := ⟨u.cusp, u.cusp.rank, u.shift⟩
/-- Coordinatewise evaluation of `toDetectorSummand` and positive-rank lift. -/
theorem to_detector_summand_rank_iff {Place : Type*} {S : Set Place}
    {u : IsobaricPiece Place} (hu : AdmissiblePiece S u.cusp) :
    (toDetectorSummand u).cusp = u.cusp ∧ (toDetectorSummand u).shift = u.shift ∧
    MinimalShiftDetector.PositiveRankSummand (toDetectorSummand u) :=
  ⟨rfl, rfl, (MinimalShiftDetector.positive_rank_summand_iff (toDetectorSummand u)).mpr hu.1⟩
/-- Projection of an `IsobaricSum Place` summand list into `MinimalShiftDetector` summands. -/
def toDetectorFamily {Place : Type*} (A : IsobaricSum Place) :
    List (MinimalShiftDetector.ShiftedSummand (CuspidalPiece Place)) :=
  A.summands.map toDetectorSummand
/-- Nonemptiness of `toDetectorFamily A` whenever `A.summands` is nonempty. -/
theorem to_detector_family_ne_nil {Place : Type*} {A : IsobaricSum Place} (hne : A.summands ≠ []) :
    toDetectorFamily A ≠ [] := fun h =>
  hne (List.eq_nil_of_length_eq_zero (by simpa [toDetectorFamily] using congrArg List.length h))
private theorem detector_rank_eq_total_rank {Place : Type*} :
    ∀ us : List (IsobaricPiece Place),
      MinimalShiftDetector.isobaricRank (us.map toDetectorSummand) = totalRank us
  | [] => MinimalShiftDetector.isobaric_rank_nil
  | u :: us => by
      rw [List.map_cons, MinimalShiftDetector.isobaric_rank_cons, detector_rank_eq_total_rank us,
        total_rank_cons]
      rfl
/-- Cross-module admissibility and ambient-rank compatibility of `toDetectorFamily A`. -/
theorem detector_family_admissible_and_rank {Place : Type*} {S : Set Place}
    {A : IsobaricSum Place} (hA : AdmissibleIsobaric S A) (hne : A.summands ≠ []) :
    MinimalShiftDetector.IsobaricSummands (toDetectorFamily A) ∧
    MinimalShiftDetector.isobaricRank (toDetectorFamily A) = A.globalRank := by
  refine ⟨(MinimalShiftDetector.isobaric_summands_iff _).mpr
    ⟨to_detector_family_ne_nil hne, fun v hv => ?_⟩, ?_⟩
  · rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (to_detector_summand_rank_iff (hA.2 u hu)).2.2
  · rw [toDetectorFamily, detector_rank_eq_total_rank, hA.1]
/-- Cross-module identification of `minimalShift` with `lowestShift` and `rightmostPole` with
`polePoint (lowestShift A)`. -/
theorem detector_minimal_shift_and_pole_eq {Place : Type*} {A : IsobaricSum Place}
    (hne : A.summands ≠ []) :
    MinimalShiftDetector.minimalShift (toDetectorFamily A) (to_detector_family_ne_nil hne) =
      lowestShift A ∧
    MinimalShiftDetector.rightmostPole (toDetectorFamily A) (to_detector_family_ne_nil hne) =
      polePoint (lowestShift A) := by
  have hmin : MinimalShiftDetector.minimalShift (toDetectorFamily A)
      (to_detector_family_ne_nil hne) = lowestShift A := by
    rw [(MinimalShiftDetector.minimal_shift_eq_iff_and_perm (toDetectorFamily A)
      (to_detector_family_ne_nil hne) (lowestShift A)).1]
    obtain ⟨⟨u₀, hu₀, hsh₀⟩, -⟩ := exists_minimal_and_maximal_summand hne
    refine ⟨⟨toDetectorSummand u₀, List.mem_map_of_mem hu₀, hsh₀⟩, fun v hv => ?_⟩
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (shift_bounds_of_mem hu).1
  exact ⟨hmin, MinimalShiftDetector.rightmost_pole_eq_of_minimal_shift (toDetectorFamily A)
    (to_detector_family_ne_nil hne) hmin⟩
/-- Cross-module synthesis: under `JacquetShalikaLaw`, stripping finitely many unitary Satake
Euler factors from `isobaricPairL P · A τ₀` preserves exact `PuncturedPoleOrder` equal to the
minimal-shift multiplicity `A.summands.count ⟨τ₀, lowestShift A⟩` at `rightmostPole`. -/
theorem isobaric_stripped_pole_order_at_rightmost {Place : Type*} {S T : Set Place} [Finite T]
    {q : Place → ℝ} {Ω : Set (CuspidalPiece Place)} {P : CuspidalPairing Place}
    (hJS : JacquetShalikaLaw S q Ω P) {A : IsobaricSum Place} (hA : SpectrumIsobaric S Ω A)
    (hne : A.summands ≠ []) {τ₀ : CuspidalPiece Place} (hτ : τ₀ ∈ Ω)
    (U : Place → MinimalShiftDetector.LocalSatakePair)
    (hU : ∀ v ∈ T, MinimalShiftDetector.UnitarySatakePair (U v)) :
    ∃ c : ℂ, MinimalShiftDetector.PuncturedPoleOrder
      (MinimalShiftDetector.modifyOutsideSet T (fun s => isobaricPairL P s A τ₀)
        (fun v => MinimalShiftDetector.pairInvFactor (U v) (lowestShift A)))
      (MinimalShiftDetector.rightmostPole (toDetectorFamily A) (to_detector_family_ne_nil hne))
      (A.summands.count ⟨τ₀, lowestShift A⟩) c := by
  obtain ⟨L, hL_ne, hL_lim⟩ := exists_punctured_pole_limit hJS hτ (lowestShift A)
    A.summands hA.2 (fun u hu => (shift_bounds_of_mem hu).1)
  obtain ⟨_, hrp_eq⟩ := detector_minimal_shift_and_pole_eq hne
  have hbase : MinimalShiftDetector.PuncturedPoleOrder (fun s => isobaricPairL P s A τ₀)
      (MinimalShiftDetector.rightmostPole (toDetectorFamily A) (to_detector_family_ne_nil hne))
      (A.summands.count ⟨τ₀, lowestShift A⟩) L := by
    rw [hrp_eq, MinimalShiftDetector.punctured_pole_order_iff]
    exact ⟨hL_ne, hL_lim⟩
  have hs₀ : 1 ≤ (MinimalShiftDetector.rightmostPole (toDetectorFamily A)
      (to_detector_family_ne_nil hne)).re + lowestShift A := by
    rw [hrp_eq]
    simp [polePoint]
  exact ⟨_, MinimalShiftDetector.strip_euler_factors_preserves_pole T
    (fun s => isobaricPairL P s A τ₀) U (lowestShift A) _ _ L hbase hU hs₀⟩

/-! ### 7. Closed Ground Producers over `ℕ`, Analytic Prototypes, and Sharpness -/
/-- Two-place finite ramified set $S_0 = \{0, 2\} \subset \mathbb{N}$ (`1 ∉ S_0`). -/
def groundRamSet : Set ℕ := {0, 2}
/-- Finiteness instance on the two-place ramified set `groundRamSet`. -/
scoped instance instFiniteGroundRam : Finite groundRamSet := (Set.finite_singleton 2).insert 0
/-- Dyadic prime-power place norm schedule $q_v = 2^{v + 1} \ge 2$ on $\mathbb{N}$. -/
def groundNorm (v : ℕ) : ℝ := (2 : ℝ) ^ (v + 1)
/-- Ground cuspidal producer 1: rank-$1$ trivial unramified constituent ($\alpha_v = 1$). -/
def cuspTriv : CuspidalPiece ℕ := ⟨1, fun v => if v = 0 ∨ v = 2 then [] else [1]⟩
/-- Ground cuspidal producer 2: rank-$1$ quadratic-sign constituent ($\alpha_v = -1$). -/
def cuspSign : CuspidalPiece ℕ := ⟨1, fun v => if v = 0 ∨ v = 2 then [] else [-1]⟩
/-- Ground cuspidal producer 3: rank-$2$ unitary tempered $\mathrm{GL}_2$ constituent $[i, -i]$. -/
def cuspTempTwo : CuspidalPiece ℕ :=
  ⟨2, fun v => if v = 0 ∨ v = 2 then [] else [Complex.I, -Complex.I]⟩
/-- Sharpness cuspidal producer 4: degenerate rank-$0$ constituent violating $1 \le d$. -/
def cuspDegZero : CuspidalPiece ℕ := ⟨0, fun _ => []⟩
/-- Auxiliary $\mathrm{GL}_1$ character with Satake eigenvalue $+i$ outside $\{0, 2\}$. -/
def plusUnitChar : CuspidalPiece ℕ := ⟨1, fun v => if v = 0 ∨ v = 2 then [] else [Complex.I]⟩
/-- Auxiliary $\mathrm{GL}_1$ character with Satake eigenvalue $-i$ outside $\{0, 2\}$. -/
def minusUnitChar : CuspidalPiece ℕ := ⟨1, fun v => if v = 0 ∨ v = 2 then [] else [-Complex.I]⟩
/-- Mixed-rank unitary cuspidal spectrum $\Omega_0 = \{\pi_{\mathrm{triv}}, \pi_{\mathrm{sgn}},
\pi_{\mathrm{GL}_2}\}$. -/
def groundSpectrum : Set (CuspidalPiece ℕ) := {cuspTriv, cuspSign, cuspTempTwo}
/-- Ground shifted summand 1: negative Speh shift $-1/2$ on `cuspTriv`. -/
def summandSpehNeg : IsobaricPiece ℕ := ⟨cuspTriv, -(1 / 2 : ℝ)⟩
/-- Ground shifted summand 2: positive Speh shift $+1/2$ on `cuspTriv`. -/
def summandSpehPos : IsobaricPiece ℕ := ⟨cuspTriv, (1 / 2 : ℝ)⟩
/-- Ground shifted summand 3: unshifted rank-$2$ summand (`shift = 0`) on `cuspTempTwo`. -/
def summandLangZero : IsobaricPiece ℕ := ⟨cuspTempTwo, 0⟩
/-- Ground shifted summand 4: positive shift `1` on `cuspSign`. -/
def summandLangOne : IsobaricPiece ℕ := ⟨cuspSign, 1⟩
/-- Ground isobaric producer 1: $2$-summand residual Speh sum on $\mathrm{GL}_2$. -/
def isobaricSpehTwo : IsobaricSum ℕ := spehIsobaric cuspTriv 2
/-- Ground isobaric producer 2: reversed $2$-summand Speh presentation $[-1/2, +1/2]$. -/
def isobaricSpehFlip : IsobaricSum ℕ := ⟨2, [summandSpehNeg, summandSpehPos]⟩
/-- Ground isobaric producer 3: mixed-rank $(2 + 1 = 3)$ distinct-shift $(0, 1)$ sum. -/
def isobaricLangThree : IsobaricSum ℕ := ⟨3, [summandLangZero, summandLangOne]⟩
/-- Ground isobaric producer 4: rank-$4$ Speh sum $\mathrm{Speh}(\pi_{\mathrm{GL}_2}, 2)$. -/
def isobaricSpehFour : IsobaricSum ℕ := spehIsobaric cuspTempTwo 2
/-- Ground isobaric producer 5: $2$-summand unitary Eisenstein sum on $\mathrm{GL}_2$. -/
def isobaricUnitTwo : IsobaricSum ℕ := mkUnitaryIsobaric [cuspTriv, cuspSign]
/-- Sharpness isobaric producer 6: mismatched ambient rank ($5 \neq 3$). -/
def isobaricSharpRank : IsobaricSum ℕ := ⟨5, [summandLangZero, summandLangOne]⟩
/-- Local-collision twin 1: rank-$2$ cuspidal $[\pi_{\mathrm{GL}_2}]$ at shift $0$. -/
def isobaricTwinCusp : IsobaricSum ℕ := mkUnitaryIsobaric [cuspTempTwo]
/-- Local-collision twin 2: rank-$2$ Eisenstein sum $\chi_{+i} \boxplus \chi_{-i}$ at shift $0$. -/
def isobaricTwinEis : IsobaricSum ℕ := mkUnitaryIsobaric [plusUnitChar, minusUnitChar]
/-- Explicit meromorphic partial $L$-pairing prototype with nonzero scale $c$. -/
def scaledCuspL (scale : ℂ) (z : ℂ) (π τ : CuspidalPiece ℕ) : ℂ :=
  if π = τ then scale * (τ.rank : ℂ) * (z - 1)⁻¹ * Complex.exp (z - 1)
  else Complex.exp (scale * (z - 1) + ((π.rank + τ.rank : ℕ) : ℂ))
/-- Ground pairing producer 1: canonical unit-scale analytic pairing on $\mathbb{N}$. -/
def groundPairingOne : CuspidalPairing ℕ := ⟨scaledCuspL 1, fun τ => (τ.rank : ℂ)⟩
/-- Ground pairing producer 2: scaled analytic pairing ($c = 2$) with residues $2 d_\tau$. -/
def groundPairingTwo : CuspidalPairing ℕ := ⟨scaledCuspL 2, fun τ => 2 * (τ.rank : ℂ)⟩
private theorem ground_norm_at_one : groundNorm 1 = 4 := by norm_num [groundNorm]
private theorem poly_eq_of_local_pair_at_one {A₁ A₂ : IsobaricSum ℕ}
    (hloc : ∀ s : ℂ, localPairFactor groundNorm 1 s A₁ cuspTriv =
      localPairFactor groundNorm 1 s A₂ cuspTriv) :
    isobaricSatakePoly groundNorm 1 A₁ = isobaricSatakePoly groundNorm 1 A₂ := by
  apply Polynomial.funext (fun w => ?_)
  by_cases hw : w = 0
  · simp [hw]
  · have hlog4_ne : (Real.log (groundNorm 1) : ℂ) ≠ 0 :=
      ground_norm_at_one ▸ Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
    have hs_arg : -(-Complex.log w / (Real.log (groundNorm 1) : ℂ)) *
        (Real.log (groundNorm 1) : ℂ) = Complex.log w := by
      rw [neg_div, neg_neg]
      exact div_mul_cancel₀ (Complex.log w) hlog4_ne
    have hspec := hloc (-Complex.log w / (Real.log (groundNorm 1) : ℂ))
    unfold localPairFactor cuspTriv at hspec
    simp only [show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by omega, ↓reduceIte, List.map_cons, star_one,
      one_mul, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hspec
    rwa [hs_arg, Complex.exp_log hw] at hspec
private def groundCharRoot (u : IsobaricPiece ℕ) : ℂ :=
  (if u.cusp.rank = 2 then -Complex.I else if u.cusp.satake 1 = [1] then 1 else -1) *
    (Real.exp (u.shift * Real.log 4) : ℂ)
private theorem char_root_eq {u : IsobaricPiece ℕ} (hu : u.cusp ∈ groundSpectrum) :
    (u.cusp = cuspTriv ∧ groundCharRoot u = (Real.exp (u.shift * Real.log 4) : ℂ)) ∨
    (u.cusp = cuspSign ∧ groundCharRoot u = -(Real.exp (u.shift * Real.log 4) : ℂ)) ∨
    (u.cusp = cuspTempTwo ∧
      groundCharRoot u = -Complex.I * (Real.exp (u.shift * Real.log 4) : ℂ)) := by
  rcases hu with hc | hc | hc
  · exact Or.inl ⟨hc, by simp [groundCharRoot, hc, cuspTriv]⟩
  · refine Or.inr (Or.inl ⟨hc, ?_⟩)
    rw [groundCharRoot, hc]
    norm_num [cuspSign]
  · rw [Set.mem_singleton_iff] at hc
    exact Or.inr (Or.inr ⟨hc, by simp [groundCharRoot, hc, cuspTempTwo]⟩)
private theorem char_root_re {u : IsobaricPiece ℕ} (hu : u.cusp ∈ groundSpectrum) :
    (u.cusp = cuspTriv ∧ (groundCharRoot u).re = Real.exp (u.shift * Real.log 4)) ∨
    (u.cusp = cuspSign ∧ (groundCharRoot u).re = -Real.exp (u.shift * Real.log 4)) ∨
    (u.cusp = cuspTempTwo ∧ (groundCharRoot u).re = 0) := by
  rcases char_root_eq hu with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hc, by rw [hr, Complex.ofReal_re]⟩
  · exact Or.inr (Or.inl ⟨hc, by rw [hr, Complex.neg_re, Complex.ofReal_re]⟩)
  · refine Or.inr (Or.inr ⟨hc, ?_⟩)
    simp only [hr, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero]
private theorem char_root_im {u : IsobaricPiece ℕ} (hu : u.cusp ∈ groundSpectrum) :
    (u.cusp = cuspTriv ∧ (groundCharRoot u).im = 0) ∨
    (u.cusp = cuspSign ∧ (groundCharRoot u).im = 0) ∨
    (u.cusp = cuspTempTwo ∧ (groundCharRoot u).im = -Real.exp (u.shift * Real.log 4)) := by
  rcases char_root_eq hu with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hc, by rw [hr, Complex.ofReal_im]⟩
  · exact Or.inr (Or.inl ⟨hc, by rw [hr, Complex.neg_im, Complex.ofReal_im, neg_zero]⟩)
  · refine Or.inr (Or.inr ⟨hc, ?_⟩)
    simp only [hr, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, neg_one_mul, zero_add]
private theorem eval_summand_poly_at_one {w : IsobaricPiece ℕ} (hw : w.cusp ∈ groundSpectrum)
    (z : ℂ) :
    (w.cusp = cuspTriv ∧ Polynomial.eval z (summandSatakePoly groundNorm 1 w) =
      1 - (Real.exp (-w.shift * Real.log 4) : ℂ) * z) ∨
    (w.cusp = cuspSign ∧ Polynomial.eval z (summandSatakePoly groundNorm 1 w) =
      1 + (Real.exp (-w.shift * Real.log 4) : ℂ) * z) ∨
    (w.cusp = cuspTempTwo ∧ Polynomial.eval z (summandSatakePoly groundNorm 1 w) =
      (1 - Complex.I * (Real.exp (-w.shift * Real.log 4) : ℂ) * z) *
        (1 + Complex.I * (Real.exp (-w.shift * Real.log 4) : ℂ) * z)) := by
  rcases hw with hc | hc | hc
  · exact Or.inl ⟨hc, by simp [summandSatakePoly, hc, ground_norm_at_one, shiftedEigen, cuspTriv]⟩
  · exact Or.inr (Or.inl ⟨hc, by simp [summandSatakePoly, hc, ground_norm_at_one, shiftedEigen,
      cuspSign, sub_neg_eq_add]⟩)
  · rw [Set.mem_singleton_iff] at hc
    exact Or.inr (Or.inr ⟨hc, by simp [summandSatakePoly, hc, ground_norm_at_one, shiftedEigen,
      cuspTempTwo, sub_neg_eq_add]⟩)
private theorem eval_summand_at_char_root {u : IsobaricPiece ℕ} (hu : u.cusp ∈ groundSpectrum) :
    Polynomial.eval (groundCharRoot u) (summandSatakePoly groundNorm 1 u) = 0 := by
  have hexp_mul : (Real.exp (-u.shift * Real.log 4) : ℂ) *
      (Real.exp (u.shift * Real.log 4) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -u.shift * Real.log 4 + u.shift * Real.log 4 = 0
      by ring, Real.exp_zero, Complex.ofReal_one]
  rcases eval_summand_poly_at_one hu (groundCharRoot u) with ⟨hc, hev⟩ | ⟨hc, hev⟩ | ⟨hc, hev⟩
  · rw [hev, show groundCharRoot u = (Real.exp (u.shift * Real.log 4) : ℂ) by
      simp [groundCharRoot, hc, cuspTriv], hexp_mul, sub_self]
  · have hr : groundCharRoot u = -(Real.exp (u.shift * Real.log 4) : ℂ) := by
      rw [groundCharRoot, hc]
      norm_num [cuspSign]
    rw [hev, hr, mul_neg, hexp_mul, add_neg_cancel]
  · rw [hev, show groundCharRoot u = -Complex.I * (Real.exp (u.shift * Real.log 4) : ℂ) by
      simp [groundCharRoot, hc, cuspTempTwo], show 1 - Complex.I *
        (Real.exp (-u.shift * Real.log 4) : ℂ) * (-Complex.I *
          (Real.exp (u.shift * Real.log 4) : ℂ)) = 1 - (Complex.I * -Complex.I) *
            ((Real.exp (-u.shift * Real.log 4) : ℂ) * (Real.exp (u.shift * Real.log 4) : ℂ)) by
              ring, show Complex.I * -Complex.I = 1 by simp, hexp_mul, mul_one, sub_self, zero_mul]
private theorem summand_eq_of_eval_char_root {w u : IsobaricPiece ℕ}
    (hw : w.cusp ∈ groundSpectrum) (hu : u.cusp ∈ groundSpectrum)
    (hev : Polynomial.eval (groundCharRoot u) (summandSatakePoly groundNorm 1 w) = 0) :
    w = u := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hshift_eq : ∀ a b : ℝ,
      Real.exp (-a * Real.log 4) * Real.exp (b * Real.log 4) = 1 → a = b := fun a b hp => by
    have h0 : -a * Real.log 4 + b * Real.log 4 = 0 :=
      Real.exp_injective ((Real.exp_add (-a * Real.log 4) (b * Real.log 4)).trans
        (hp.trans Real.exp_zero.symm))
    exact (mul_eq_zero.mp (show (b - a) * Real.log 4 = 0 by linarith)).elim
      (fun _ => by linarith) (fun _ => by linarith)
  have hp_pos : 0 < Real.exp (-w.shift * Real.log 4) * Real.exp (u.shift * Real.log 4) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rcases eval_summand_poly_at_one hw (groundCharRoot u) with ⟨hwc, hwe⟩ | ⟨hwc, hwe⟩ | ⟨hwc, hwe⟩
  · have hre := congrArg Complex.re (hwe ▸ hev)
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    rcases char_root_re hu with ⟨huc, hur⟩ | ⟨_, hur⟩ | ⟨_, hur⟩
    · simp only [hur] at hre
      exact isobaric_piece_ext (hwc.trans huc.symm) (hshift_eq w.shift u.shift (by linarith))
    · simp only [hur, mul_neg, sub_neg_eq_add] at hre
      linarith
    · simp only [hur, mul_zero] at hre
      linarith
  · have hre := congrArg Complex.re (hwe ▸ hev)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    rcases char_root_re hu with ⟨_, hur⟩ | ⟨huc, hur⟩ | ⟨_, hur⟩
    · simp only [hur] at hre
      linarith
    · simp only [hur, mul_neg] at hre
      exact isobaric_piece_ext (hwc.trans huc.symm) (hshift_eq w.shift u.shift (by linarith))
    · simp only [hur, mul_zero] at hre
      linarith
  · rcases mul_eq_zero.mp (hwe ▸ hev) with h1 | h2
    · have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
        zero_add, sub_zero, zero_sub, sub_neg_eq_add, Complex.zero_re] at hre
      rcases char_root_im hu with ⟨_, hui⟩ | ⟨_, hui⟩ | ⟨huc, hui⟩
      · simp only [hui, mul_zero] at hre
        linarith
      · simp only [hui, mul_zero] at hre
        linarith
      · simp only [hui, mul_neg] at hre
        exact isobaric_piece_ext (hwc.trans huc.symm) (hshift_eq w.shift u.shift (by linarith))
    · exfalso
      have hre := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
        zero_add, sub_zero, zero_sub, neg_mul, Complex.zero_re] at hre
      rcases char_root_im hu with ⟨_, hui⟩ | ⟨_, hui⟩ | ⟨_, hui⟩
      · simp only [hui, mul_zero] at hre
        linarith
      · simp only [hui, mul_zero] at hre
        linarith
      · simp only [hui, mul_neg, neg_neg] at hre
        linarith [mul_pos (Real.exp_pos (-(w.shift * Real.log 4)))
          (Real.exp_pos (u.shift * Real.log 4))]
private theorem not_ram_iff {v : ℕ} (hv : v ∉ groundRamSet) : ¬ (v = 0 ∨ v = 2) := by
  simpa [groundRamSet] using hv
private theorem ground_mem_admissible {π : CuspidalPiece ℕ} (hπ : π ∈ groundSpectrum) :
    AdmissiblePiece groundRamSet π := by
  rcases hπ with rfl | rfl | rfl
  · exact ⟨le_rfl, fun v hv => by simp [cuspTriv, not_ram_iff hv], fun v hv α hα =>
      (show α = 1 by simpa [cuspTriv, not_ram_iff hv] using hα) ▸ one_ne_zero⟩
  · exact ⟨le_rfl, fun v hv => by simp [cuspSign, not_ram_iff hv], fun v hv α hα =>
      (show α = -1 by simpa [cuspSign, not_ram_iff hv] using hα) ▸ neg_ne_zero.mpr one_ne_zero⟩
  · refine ⟨by norm_num [cuspTempTwo], fun v hv => by simp [cuspTempTwo, not_ram_iff hv],
      fun v hv α hα => ?_⟩
    exact (show α = Complex.I ∨ α = -Complex.I by simpa [cuspTempTwo, not_ram_iff hv] using hα).elim
      (fun h => h ▸ Complex.I_ne_zero) (fun h => h ▸ neg_ne_zero.mpr Complex.I_ne_zero)
private theorem ground_perm_of_poly_eq :
    ∀ (us₁ us₂ : List (IsobaricPiece ℕ)),
      (∀ u ∈ us₁, u.cusp ∈ groundSpectrum) → (∀ u ∈ us₂, u.cusp ∈ groundSpectrum) →
      listSatakePoly groundNorm 1 us₁ = listSatakePoly groundNorm 1 us₂ → List.Perm us₁ us₂
  | [], us₂, _, h₂, heq => by
      cases us₂ with
      | nil => exact List.Perm.nil
      | cons w ws =>
          exfalso
          have hdeg := congrArg Polynomial.natDegree heq
          have hw_adm := ground_mem_admissible (h₂ w List.mem_cons_self)
          have hdw := nat_degree_summand_satake groundNorm (v := 1) (by simp [groundRamSet]) hw_adm
          have hws_ne : (ws.map (summandSatakePoly groundNorm 1)).prod ≠ 0 :=
            isobaric_satake_poly_ne_zero groundNorm 1 ⟨0, ws⟩
          have hd_rhs : (listSatakePoly groundNorm 1 (w :: ws)).natDegree =
              w.cusp.rank + (ws.map (summandSatakePoly groundNorm 1)).prod.natDegree := by
            rw [listSatakePoly, List.map_cons, List.prod_cons,
              Polynomial.natDegree_mul (summand_satake_poly_ne_zero groundNorm 1 w) hws_ne, hdw]
          rw [show (listSatakePoly groundNorm 1 []).natDegree = 0 by simp [listSatakePoly],
            hd_rhs] at hdeg
          have hpos : 1 ≤ w.cusp.rank := hw_adm.1
          omega
  | u :: us₁, us₂, h₁, h₂, heq => by
      have hu : u.cusp ∈ groundSpectrum := h₁ u List.mem_cons_self
      have hu_mem₂ : u ∈ us₂ := by
        have hev_lhs : Polynomial.eval (groundCharRoot u)
            (listSatakePoly groundNorm 1 (u :: us₁)) = 0 := by
          rw [listSatakePoly, List.map_cons, List.prod_cons, Polynomial.eval_mul,
            eval_summand_at_char_root hu, zero_mul]
        rw [heq, listSatakePoly, Polynomial.eval_list_prod] at hev_lhs
        rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hev_lhs) with ⟨p, hp, hp0⟩
        rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
        rwa [← summand_eq_of_eval_char_root (h₂ w hw) hu hp0]
      have hcancel : listSatakePoly groundNorm 1 us₁ =
          listSatakePoly groundNorm 1 (us₂.erase u) := by
        apply mul_left_cancel₀ (summand_satake_poly_ne_zero groundNorm 1 u)
        rw [show summandSatakePoly groundNorm 1 u * listSatakePoly groundNorm 1 us₁ =
          listSatakePoly groundNorm 1 (u :: us₁) by simp [listSatakePoly],
          list_satake_poly_erase groundNorm 1 hu_mem₂, heq]
      exact ((ground_perm_of_poly_eq us₁ (us₂.erase u)
        (fun w hw => h₁ w (List.mem_cons_of_mem u hw))
        (fun w hw => h₂ w (List.mem_of_mem_erase hw)) hcancel).cons u).trans
        (List.perm_cons_erase hu_mem₂).symm
private theorem offdiag_scaled_tendsto (c : ℂ) {π τ : CuspidalPiece ℕ} (hne : π ≠ τ) (z₀ : ℂ) :
    scaledCuspL c z₀ π τ ≠ 0 ∧ Filter.Tendsto (fun z => scaledCuspL c z π τ)
      (nhdsWithin z₀ {z₀}ᶜ) (nhds (scaledCuspL c z₀ π τ)) := by
  have hcont : ContinuousAt (fun z : ℂ =>
      Complex.exp (c * (z - 1) + ((π.rank + τ.rank : ℕ) : ℂ))) z₀ :=
    (Complex.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const)).continuousAt
  have hlim : Filter.Tendsto (fun z : ℂ => Complex.exp (c * (z - 1) + ((π.rank + τ.rank : ℕ) : ℂ)))
      (nhdsWithin z₀ {z₀}ᶜ) (nhds (scaledCuspL c z₀ π τ)) := by
    simpa only [scaledCuspL, hne, ↓reduceIte] using
      (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto : Filter.Tendsto _ (nhdsWithin z₀ {z₀}ᶜ) _)
  exact ⟨by simp [scaledCuspL, hne, Complex.exp_ne_zero],
    hlim.congr (fun z => by simp [scaledCuspL, hne])⟩
/-- Every nonzero-scale analytic prototype `scaledCuspL c` ($c \neq 0$) satisfies
`JacquetShalikaLaw`. -/
theorem scaled_cusp_pairing_law {c : ℂ} (hc : c ≠ 0) :
    JacquetShalikaLaw groundRamSet groundNorm groundSpectrum
      ⟨scaledCuspL c, fun τ => c * (τ.rank : ℂ)⟩ := by
  refine ⟨fun A₁ A₂ h₁ h₂ hloc τ _ s =>
    list_pair_l_perm ⟨scaledCuspL c, fun τ' => c * (τ'.rank : ℂ)⟩ s
      (ground_perm_of_poly_eq A₁.summands A₂.summands h₁.2 h₂.2 (poly_eq_of_local_pair_at_one
        (fun s' => hloc 1 (by simp [groundRamSet]) cuspTriv (Or.inl rfl) s'))) τ, ?_,
    fun π _ τ _ hne => offdiag_scaled_tendsto c hne 1, ?_⟩
  · intro π _ τ hτ z₀ hz₀
    by_cases hdiag : π = τ
    · subst hdiag
      dsimp only
      have hz1 : z₀ - 1 ≠ 0 := fun h0 => by
        linarith [show (z₀ - 1).re = 0 from congrArg Complex.re h0, Complex.sub_re z₀ 1,
          Complex.one_re]
      have hrk_pos : 1 ≤ π.rank := (ground_mem_admissible hτ).1
      have hrk_ne : (π.rank : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcont : ContinuousAt (fun z : ℂ =>
          c * (π.rank : ℂ) * (z - 1)⁻¹ * Complex.exp (z - 1)) z₀ :=
        ((continuousAt_const.mul ((continuous_id.sub continuous_const).continuousAt.inv₀ hz1)).mul
          (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).continuousAt)
      have hlim : Filter.Tendsto (fun z : ℂ => c * (π.rank : ℂ) * (z - 1)⁻¹ * Complex.exp (z - 1))
          (nhdsWithin z₀ {z₀}ᶜ) (nhds (scaledCuspL c z₀ π π)) := by
        simpa only [scaledCuspL, ↓reduceIte] using
          (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto : Filter.Tendsto _ (nhdsWithin z₀ _) _)
      exact ⟨by simp only [scaledCuspL, ↓reduceIte]
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hrk_ne) (inv_ne_zero hz1))
                  (Complex.exp_ne_zero (z₀ - 1)), hlim.congr (fun z => by simp [scaledCuspL])⟩
    · exact offdiag_scaled_tendsto c hdiag z₀
  · intro τ hτ
    dsimp only
    have hrk_pos : 1 ≤ τ.rank := (ground_mem_admissible hτ).1
    refine ⟨mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega)), ?_⟩
    have hcont : ContinuousAt (fun z : ℂ => c * (τ.rank : ℂ) * Complex.exp (z - 1)) 1 :=
      continuousAt_const.mul
        (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).continuousAt
    have hlim : Filter.Tendsto (fun z : ℂ => c * (τ.rank : ℂ) * Complex.exp (z - 1))
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (c * (τ.rank : ℂ))) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto :
        Filter.Tendsto _ (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) _)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hz)
    simp only [scaledCuspL, ↓reduceIte]
    calc c * (τ.rank : ℂ) * Complex.exp (z - 1)
        = (z - 1) * (z - 1)⁻¹ * (c * (τ.rank : ℂ) * Complex.exp (z - 1)) := by
            rw [mul_inv_cancel₀ hz1, one_mul]
      _ = (z - 1) * (c * (τ.rank : ℂ) * (z - 1)⁻¹ * Complex.exp (z - 1)) := by ring
/-- Closed ground verification 1: place norm validity and admissibility of cuspidal producers. -/
theorem ground_pieces_admissible :
    ValidPlaceNorm groundRamSet groundNorm ∧ AdmissiblePiece groundRamSet cuspTriv ∧
    AdmissiblePiece groundRamSet cuspSign ∧ AdmissiblePiece groundRamSet cuspTempTwo :=
  ⟨fun v _ => by linarith [show groundNorm v = (2 : ℝ) ^ (v + 1) from rfl,
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ v + 1)],
    ground_mem_admissible (Or.inl rfl), ground_mem_admissible (Or.inr (Or.inl rfl)),
    ground_mem_admissible (Or.inr (Or.inr rfl))⟩
/-- Exact polynomial degrees of `summandSatakePoly` at $v = 1$ across all four ground summands. -/
theorem ground_summand_satake_degrees :
    (summandSatakePoly groundNorm 1 summandSpehNeg).natDegree = 1 ∧
    (summandSatakePoly groundNorm 1 summandSpehPos).natDegree = 1 ∧
    (summandSatakePoly groundNorm 1 summandLangZero).natDegree = 2 ∧
    (summandSatakePoly groundNorm 1 summandLangOne).natDegree = 1 := by
  obtain ⟨-, ht, hs, h2⟩ := ground_pieces_admissible
  have hv1 : (1 : ℕ) ∉ groundRamSet := by simp [groundRamSet]
  exact ⟨nat_degree_summand_satake groundNorm hv1 ht, nat_degree_summand_satake groundNorm hv1 ht,
    nat_degree_summand_satake groundNorm hv1 h2, nat_degree_summand_satake groundNorm hv1 hs⟩
/-- Closed ground verification 2: `JacquetShalikaLaw` and summand shift inequalities. -/
theorem ground_pairings_and_summands_valid :
    JacquetShalikaLaw groundRamSet groundNorm groundSpectrum groundPairingOne ∧
    JacquetShalikaLaw groundRamSet groundNorm groundSpectrum groundPairingTwo ∧
    summandSpehNeg.shift < summandSpehPos.shift ∧
    summandLangZero.shift < summandLangOne.shift := by
  have heq1 : (⟨scaledCuspL 1, fun τ => 1 * (τ.rank : ℂ)⟩ : CuspidalPairing ℕ) = groundPairingOne :=
    cuspidal_pairing_ext (fun _ _ _ => rfl) (by simp [groundPairingOne])
  exact ⟨heq1 ▸ scaled_cusp_pairing_law one_ne_zero, scaled_cusp_pairing_law two_ne_zero,
    by norm_num [summandSpehNeg, summandSpehPos], by simp [summandLangZero, summandLangOne]⟩
private theorem speh_two_summands_eq :
    isobaricSpehTwo.summands = [summandSpehPos, summandSpehNeg] := by
  have hr2 : List.range 2 = [0, 1] := rfl
  unfold isobaricSpehTwo spehIsobaric spehSummands
  dsimp only
  rw [hr2, List.map_cons, List.map_cons, List.map_nil]
  exact List.cons_eq_cons.mpr ⟨isobaric_piece_ext rfl (by norm_num [spehShift, summandSpehPos]),
    List.cons_eq_cons.mpr ⟨isobaric_piece_ext rfl (by norm_num [spehShift, summandSpehNeg]), rfl⟩⟩
private theorem speh_two_ne_nil : isobaricSpehTwo.summands ≠ [] := by
  rw [speh_two_summands_eq]
  exact List.cons_ne_nil _ _
/-- Closed ground verification 3: Speh equivalence between `isobaricSpehTwo` and `isobaricSpehFlip`
and shift symmetry of `isobaricSpehFour`. -/
theorem ground_speh_examples_valid :
    SatakeMatchOutside groundRamSet groundNorm isobaricSpehTwo isobaricSpehFlip ∧
    IsobaricEquiv groundPairingOne isobaricSpehTwo isobaricSpehFlip ∧
    isobaricSpehTwo ≠ isobaricSpehFlip ∧ ShiftSymmetric isobaricSpehFour := by
  obtain ⟨-, hadm_t, -, hadm_2⟩ := ground_pieces_admissible
  obtain ⟨hlaw1, -, -, -⟩ := ground_pairings_and_summands_valid
  have hspec_s2 := (speh_isobaric_properties (Ω := groundSpectrum) hadm_t (Or.inl rfl)
    (k := 2) (by omega)).1
  have hflip_mem : ∀ {u : IsobaricPiece ℕ}, u ∈ isobaricSpehFlip.summands → u.cusp = cuspTriv :=
    fun hu => (List.mem_cons.mp hu).elim (fun h => h ▸ rfl)
      (fun h => (List.mem_singleton.mp h) ▸ rfl)
  have hspec_flip : SpectrumIsobaric groundRamSet groundSpectrum isobaricSpehFlip :=
    ⟨⟨by simp [isobaricSpehFlip, totalRank, summandSpehNeg, summandSpehPos, cuspTriv],
      fun _ hu => hflip_mem hu ▸ hadm_t⟩, fun _ hu => hflip_mem hu ▸ Or.inl rfl⟩
  have hmatch_speh : SatakeMatchOutside groundRamSet groundNorm isobaricSpehTwo
      isobaricSpehFlip := fun v _ => list_satake_poly_perm groundNorm v
        (speh_two_summands_eq ▸ List.Perm.swap summandSpehNeg summandSpehPos [])
  have hne_speh : isobaricSpehTwo ≠ isobaricSpehFlip := fun heq => by
    have hsh := congrArg IsobaricPiece.shift
      (List.cons.inj (speh_two_summands_eq ▸ congrArg IsobaricSum.summands heq)).1
    norm_num [summandSpehPos, summandSpehNeg] at hsh
  exact ⟨hmatch_speh, (isobaric_multiset_eq_of_satake_eq_outside hlaw1 hspec_s2 hspec_flip
    hmatch_speh).2.2.2, hne_speh, (speh_isobaric_properties (Ω := groundSpectrum) hadm_2
      (Or.inr (Or.inr rfl)) (k := 2) (by omega)).2.1⟩
/-- Closed ground verification 4: mixed-rank distinct-shift admissibility of `isobaricLangThree`
and unitary admissibility of `isobaricUnitTwo`. -/
theorem ground_mixed_and_unitary_valid :
    SpectrumIsobaric groundRamSet groundSpectrum isobaricLangThree ∧
    lowestShift isobaricLangThree < maximalShift isobaricLangThree ∧
    SpectrumIsobaric groundRamSet groundSpectrum isobaricUnitTwo ∧
    UnitaryIsobaric isobaricUnitTwo := by
  obtain ⟨-, hadm_t, hadm_s, hadm_2⟩ := ground_pieces_admissible
  have hspec_lang : SpectrumIsobaric groundRamSet groundSpectrum isobaricLangThree :=
    ⟨⟨by simp [isobaricLangThree, totalRank, summandLangZero, summandLangOne, cuspTempTwo,
      cuspSign], fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hadm_2)
        (fun h => (List.mem_singleton.mp h) ▸ hadm_s)⟩,
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ Or.inr (Or.inr rfl))
        (fun h => (List.mem_singleton.mp h) ▸ Or.inr (Or.inl rfl))⟩
  have hunit_mem : ∀ {u : IsobaricPiece ℕ}, u ∈ isobaricUnitTwo.summands →
      u = ⟨cuspTriv, 0⟩ ∨ u = ⟨cuspSign, 0⟩ := fun hu => by
    simpa [isobaricUnitTwo, mkUnitaryIsobaric, eq_comm] using hu
  have hspec_unit : SpectrumIsobaric groundRamSet groundSpectrum isobaricUnitTwo :=
    ⟨⟨(unitary_mk_unitary_isobaric [cuspTriv, cuspSign]).2, fun u hu =>
      (hunit_mem hu).elim (fun h => h ▸ hadm_t) (fun h => h ▸ hadm_s)⟩,
      fun u hu => (hunit_mem hu).elim (fun h => h ▸ Or.inl rfl)
        (fun h => h ▸ Or.inr (Or.inl rfl))⟩
  exact ⟨hspec_lang, by simp [lowestShift, maximalShift, isobaricLangThree, listMinShift,
    listMaxShift, summandLangZero, summandLangOne], hspec_unit,
    (unitary_mk_unitary_isobaric [cuspTriv, cuspSign]).1⟩
/-- Distinctness of the ground pairings `groundPairingOne` and `groundPairingTwo` and the
auxiliary unitary characters `plusUnitChar` and `minusUnitChar`. -/
theorem ground_twin_chars_ne :
    groundPairingOne ≠ groundPairingTwo ∧ plusUnitChar ≠ minusUnitChar := by
  refine ⟨fun hp_eq => ?_, fun heq => ?_⟩
  · have hres := congrArg (fun P => P.poleRes cuspTriv) hp_eq
    simp [groundPairingOne, groundPairingTwo, cuspTriv] at hres
  · have hs := congrArg (fun π => π.satake 1) heq
    simp only [plusUnitChar, minusUnitChar, show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by omega,
      ↓reduceIte, List.cons.injEq, and_true] at hs
    linarith [show (1 : ℝ) = -1 by simpa using congrArg Complex.im hs]
/-- Admissibility of the local-collision twins `isobaricTwinCusp` and `isobaricTwinEis`, minimal
shift of `isobaricSharpRank`, and trivial polynomial of `cuspDegZero`. -/
theorem ground_twin_and_sharp_properties :
    AdmissibleIsobaric groundRamSet isobaricTwinCusp ∧
    AdmissibleIsobaric groundRamSet isobaricTwinEis ∧
    lowestShift isobaricSharpRank = 0 ∧
    isobaricSatakePoly groundNorm 1 (spehIsobaric cuspDegZero 2) = 1 := by
  have hadm_plus : AdmissiblePiece groundRamSet plusUnitChar :=
    ⟨le_rfl, fun v hv => by simp [plusUnitChar, not_ram_iff hv], fun v hv α hα =>
      (show α = Complex.I by simpa [plusUnitChar, not_ram_iff hv] using hα) ▸ Complex.I_ne_zero⟩
  have hadm_minus : AdmissiblePiece groundRamSet minusUnitChar :=
    ⟨le_rfl, fun v hv => by simp [minusUnitChar, not_ram_iff hv], fun v hv α hα =>
      (show α = -Complex.I by simpa [minusUnitChar, not_ram_iff hv] using hα) ▸
        neg_ne_zero.mpr Complex.I_ne_zero⟩
  refine ⟨⟨(unitary_mk_unitary_isobaric [cuspTempTwo]).2, fun u hu => ?_⟩,
    ⟨(unitary_mk_unitary_isobaric [plusUnitChar, minusUnitChar]).2, fun u hu => ?_⟩,
    by simp [lowestShift, isobaricSharpRank, listMinShift, summandLangZero, summandLangOne],
    by simp [isobaricSatakePoly, listSatakePoly, spehIsobaric, spehSummands,
      show List.range 2 = [0, 1] from rfl, summandSatakePoly, cuspDegZero]⟩
  · exact (show u = ⟨cuspTempTwo, 0⟩ by simpa [isobaricTwinCusp, mkUnitaryIsobaric, eq_comm]
      using hu) ▸ ground_pieces_admissible.2.2.2
  · exact (show u = ⟨plusUnitChar, 0⟩ ∨ u = ⟨minusUnitChar, 0⟩ by
      simpa [isobaricTwinEis, mkUnitaryIsobaric, eq_comm] using hu).elim
        (fun h => h ▸ hadm_plus) (fun h => h ▸ hadm_minus)
/-- Closed ground verification 5 (sharpness): rank degeneracy, ambient rank mismatch, and local
$\mathrm{GL}_2$ vs $\chi_{+i} \boxplus \chi_{-i}$ collision without `JacquetShalikaLaw`. -/
theorem ground_sharpness_verifications :
    ¬ AdmissiblePiece groundRamSet cuspDegZero ∧
    ¬ AdmissibleIsobaric groundRamSet isobaricSharpRank ∧
    SatakeMatchOutside groundRamSet groundNorm isobaricTwinCusp isobaricTwinEis ∧
    Multiset.ofList isobaricTwinCusp.summands ≠ Multiset.ofList isobaricTwinEis.summands := by
  refine ⟨fun h => Nat.not_succ_le_zero 0 h.1, fun h => ?_, fun v hv => ?_, fun hmeq => ?_⟩
  · have h1 := h.1
    simp [isobaricSharpRank, totalRank, summandLangZero, summandLangOne, cuspTempTwo,
      cuspSign] at h1
  · unfold isobaricSatakePoly listSatakePoly isobaricTwinCusp isobaricTwinEis mkUnitaryIsobaric
      summandSatakePoly cuspTempTwo plusUnitChar minusUnitChar shiftedEigen
    simp [not_ram_iff hv]
  · have hl := (Multiset.coe_eq_coe.mp hmeq).length_eq
    simp [isobaricTwinCusp, isobaricTwinEis, mkUnitaryIsobaric] at hl
/-- Closed cross-module synthesis verification on `isobaricSpehTwo` with finite Euler-factor
stripping at `groundPlaceSatake 0`. -/
theorem ground_detector_speh_pole_synthesis :
    MinimalShiftDetector.IsobaricSummands (toDetectorFamily isobaricSpehTwo) ∧
    (∃ hne : toDetectorFamily isobaricSpehTwo ≠ [],
      MinimalShiftDetector.rightmostPole (toDetectorFamily isobaricSpehTwo) hne = (3 / 2 : ℂ)) ∧
    ∃ c : ℂ, MinimalShiftDetector.PuncturedPoleOrder
      (MinimalShiftDetector.modifyOutsideSet ({1} : Set ℕ)
        (fun s => isobaricPairL groundPairingOne s isobaricSpehTwo cuspTriv)
        (fun _ => MinimalShiftDetector.pairInvFactor
          (MinimalShiftDetector.groundPlaceSatake 0) (-1 / 2)))
      (3 / 2 : ℂ) 1 c := by
  obtain ⟨-, hadm_t, -, -⟩ := ground_pieces_admissible
  obtain ⟨hlaw1, -, -, -⟩ := ground_pairings_and_summands_valid
  obtain ⟨hspec2, -, hmin2, -⟩ :=
    speh_isobaric_properties (Ω := groundSpectrum) hadm_t (Or.inl rfl) (k := 2) (by omega)
  have hrp : MinimalShiftDetector.rightmostPole (toDetectorFamily isobaricSpehTwo)
      (to_detector_family_ne_nil speh_two_ne_nil) = (3 / 2 : ℂ) := by
    rw [(detector_minimal_shift_and_pole_eq speh_two_ne_nil).2, isobaricSpehTwo, hmin2]
    norm_num [polePoint]
  have hstrip := isobaric_stripped_pole_order_at_rightmost (A := isobaricSpehTwo)
    (T := ({1} : Set ℕ)) hlaw1 hspec2 speh_two_ne_nil (Or.inl rfl : cuspTriv ∈ groundSpectrum)
    (fun _ => MinimalShiftDetector.groundPlaceSatake 0)
    (fun _ _ => MinimalShiftDetector.ground_place_satake_unitary 0)
  have hlow_val : lowestShift isobaricSpehTwo = -1 / 2 := by
    rw [isobaricSpehTwo, hmin2]
    norm_num
  have hcnt : isobaricSpehTwo.summands.count ⟨cuspTriv, lowestShift isobaricSpehTwo⟩ = 1 := by
    have hne_pn : summandSpehPos ≠ summandSpehNeg := fun h => by
      norm_num [summandSpehPos, summandSpehNeg] at h
    rw [speh_two_summands_eq, isobaric_piece_ext (u₁ := ⟨cuspTriv, lowestShift isobaricSpehTwo⟩)
      (u₂ := summandSpehNeg) rfl (by norm_num [hlow_val, summandSpehNeg]),
      List.count_cons_of_ne hne_pn, List.count_singleton_self]
  rw [hrp, hcnt, hlow_val] at hstrip
  exact ⟨(detector_family_admissible_and_rank hspec2.1 speh_two_ne_nil).1,
    ⟨to_detector_family_ne_nil speh_two_ne_nil, hrp⟩, hstrip⟩
/-- Existential theorem certifying simultaneous non-vacuity of structural predicates. -/
theorem exists_structural_isobaric_predicates :
    (∃ q : ℕ → ℝ, ValidPlaceNorm groundRamSet q) ∧
    (∃ π : CuspidalPiece ℕ, AdmissiblePiece groundRamSet π) ∧
    (∃ A : IsobaricSum ℕ, AdmissibleIsobaric groundRamSet A) ∧
    (∃ A : IsobaricSum ℕ, UnitaryIsobaric A) :=
  ⟨⟨groundNorm, ground_pieces_admissible.1⟩, ⟨cuspTriv, ground_pieces_admissible.2.1⟩,
    ⟨isobaricUnitTwo, ground_mixed_and_unitary_valid.2.2.1.1⟩,
    ⟨isobaricUnitTwo, ground_mixed_and_unitary_valid.2.2.2⟩⟩
/-- Existential theorem certifying non-vacuity of symmetry and analytic predicates. -/
theorem exists_analytic_isobaric_predicates :
    (∃ A : IsobaricSum ℕ, ShiftSymmetric A) ∧
    (∃ A : IsobaricSum ℕ, SpectrumIsobaric groundRamSet groundSpectrum A) ∧
    (∃ P : CuspidalPairing ℕ, JacquetShalikaLaw groundRamSet groundNorm groundSpectrum P) :=
  ⟨⟨isobaricSpehFour, ground_speh_examples_valid.2.2.2⟩,
    ⟨isobaricLangThree, ground_mixed_and_unitary_valid.1⟩,
    ⟨groundPairingOne, ground_pairings_and_summands_valid.1⟩⟩
/-- Existential theorem certifying distinct isobaric sums matching outside `groundRamSet`. -/
theorem exists_distinct_satake_equiv :
    ∃ A₁ A₂ : IsobaricSum ℕ, A₁ ≠ A₂ ∧
      SatakeMatchOutside groundRamSet groundNorm A₁ A₂ ∧
      IsobaricEquiv groundPairingOne A₁ A₂ :=
  ⟨isobaricSpehTwo, isobaricSpehFlip, ground_speh_examples_valid.2.2.1,
    ground_speh_examples_valid.1, ground_speh_examples_valid.2.1⟩

end NumberTheory.Automorphic.GeneralIsobaricUnique
end
