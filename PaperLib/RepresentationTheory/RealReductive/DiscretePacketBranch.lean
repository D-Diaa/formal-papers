module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Discrete Series Vogan L-Packets and Local Gan-Gross-Prasad Branching for Real Unitary Groups

This module formalizes the combinatorial, chamber-geometric, and spectral Fourier theory of regular
discrete-series Vogan L-packets for real unitary pure inner forms and the local Gan-Gross-Prasad
branching multiplicity-one theorem established by H. He (2017) and R. Beuzart-Plessis (2020).

Given a rank parameter, regular shifted Harish-Chandra parameters determine strictly decreasing
spectral exponents with fixed parity congruence modulo two and partition the discrete-series Vogan
packet across pure inner form signatures into binomial slices summing to two to the rank. For a
corank-one pair of regular parameters, opposite spectral parity forces disjoint chamber walls, and
the relative inversion counts determine a unique root-aligned representation pair whose signatures
satisfy the Hermitian corank-one step law and match the trace-formula component-group spectral
projection, collapsing under Cauchy interlacing to classical Weyl compact branching.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.DiscretePacketBranch

/-! ### Pure Inner Form Signatures of Real Unitary Groups -/

/-- Signature of a non-degenerate Hermitian space splitting into positive and negative ranks. -/
structure PureSig where
  /-- Positive definite rank of the Hermitian form. -/
  pos : ℕ
  /-- Negative definite rank of the Hermitian form. -/
  neg : ℕ
/-- Extensionality for pure inner form signatures. -/
@[scoped ext] theorem pure_sig_ext {S₁ S₂ : PureSig} (hp : S₁.pos = S₂.pos) (hn : S₁.neg = S₂.neg) :
    S₁ = S₂ := match S₁, S₂, hp, hn with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Canonical default pure inner form signature of rank two. -/
scoped instance instInhabitedSig : Inhabited PureSig := ⟨{ pos := 1, neg := 1 }⟩
/-- Decidable equality on pure inner form signatures. -/
scoped instance instEqSig : DecidableEq PureSig := fun S₁ S₂ => if hp : S₁.pos = S₂.pos then
    if hn : S₁.neg = S₂.neg then isTrue (pure_sig_ext hp hn)
    else isFalse (fun h => hn (congrArg PureSig.neg h))
  else isFalse (fun h => hp (congrArg PureSig.pos h))
/-- Total Hermitian rank of a pure inner form signature. -/
def sigRank (S : PureSig) : ℕ := S.pos + S.neg
/-- Signed Hermitian index measuring positive minus negative rank. -/
def sigIndex (S : PureSig) : ℤ := (S.pos : ℤ) - (S.neg : ℤ)
/-- Conjugate signature obtained by negating the ambient Hermitian form. -/
def sigSwap (S : PureSig) : PureSig := { pos := S.neg, neg := S.pos }
/-- Total rank evaluation on an explicit signature constructor. -/
@[scoped simp] theorem sig_rank_mk (p q : ℕ) : sigRank { pos := p, neg := q } = p + q := rfl
/-- Signed index evaluation on an explicit signature constructor. -/
@[scoped simp]
theorem sig_index_mk (p q : ℕ) : sigIndex { pos := p, neg := q } = (p : ℤ) - (q : ℤ) := rfl
/-- Conjugate signature evaluation on an explicit signature constructor. -/
@[scoped simp]
theorem sig_swap_mk (p q : ℕ) : sigSwap { pos := p, neg := q } = { pos := q, neg := p } := rfl
/-- Swapping positive and negative Hermitian ranks is an involution. -/
theorem sig_swap_involutive (S : PureSig) : sigSwap (sigSwap S) = S := rfl
/-- Swapping positive and negative ranks preserves total Hermitian rank and negates index. -/
theorem sig_swap_rank_and_index (S : PureSig) :
    sigRank (sigSwap S) = sigRank S ∧ sigIndex (sigSwap S) = -sigIndex S := by
  refine ⟨Nat.add_comm S.neg S.pos, ?_⟩
  unfold sigIndex sigSwap
  ring
/-- Linear reconstruction of doubled positive and negative ranks from rank and signed index. -/
theorem two_mul_ranks_eq_rank_idx (S : PureSig) : 2 * (S.pos : ℤ) = (sigRank S : ℤ) + sigIndex S ∧
      2 * (S.neg : ℤ) = (sigRank S : ℤ) - sigIndex S := by
  unfold sigRank sigIndex
  exact ⟨by omega, by omega⟩
/-- Predicate asserting that a signature belongs to a pure inner form of fixed rank. -/
def IsPureSig (m : ℕ) (S : PureSig) : Prop := S.pos + S.neg = m
/-- Unfolding equivalence for the pure inner form signature predicate. -/
@[scoped simp]
theorem is_pure_sig_iff (m : ℕ) (S : PureSig) : IsPureSig m S ↔ S.pos + S.neg = m := Iff.rfl
/-- Decidability of the fixed-rank pure inner form signature condition. -/
scoped instance instDecPure (m : ℕ) (S : PureSig) : Decidable (IsPureSig m S) :=
  inferInstanceAs (Decidable (S.pos + S.neg = m))
/-- Signature conjugation preserves the fixed-rank pure inner form condition. -/
theorem is_pure_sig_swap {m : ℕ} {S : PureSig} (hS : IsPureSig m S) :
    IsPureSig m (sigSwap S) := by simpa only [IsPureSig, sigSwap, Nat.add_comm] using hS
/-- Pure inner form signatures of the same rank with equal positive rank coincide. -/
theorem eq_of_pure_sig_eq_pos {m : ℕ} {S₁ S₂ : PureSig}
    (h₁ : IsPureSig m S₁) (h₂ : IsPureSig m S₂) (hp : S₁.pos = S₂.pos) : S₁ = S₂ := by
  rw [is_pure_sig_iff] at h₁ h₂
  apply pure_sig_ext hp
  omega
/-- Pure inner form signatures of the same rank with equal signed index coincide. -/
theorem eq_of_pure_sig_eq_idx {m : ℕ} {S₁ S₂ : PureSig}
    (h₁ : IsPureSig m S₁) (h₂ : IsPureSig m S₂) (hi : sigIndex S₁ = sigIndex S₂) : S₁ = S₂ := by
  rw [is_pure_sig_iff] at h₁ h₂
  unfold sigIndex at hi
  exact pure_sig_ext (by omega) (by omega)
/-- Positive definite compact signature of rank three. -/
def compactSigThree : PureSig := { pos := 3, neg := 0 }
/-- Indefinite Lorentzian unitary signature of rank three. -/
def lorentzSigThree : PureSig := { pos := 2, neg := 1 }
/-- Split signature of rank four with equal positive and negative ranks. -/
def splitSigFour : PureSig := { pos := 2, neg := 2 }
/-- Ground verification of fields, rank, index, and pure-form membership on signatures. -/
theorem pure_sig_ground_checks : compactSigThree.pos = 3 ∧ lorentzSigThree.neg = 1 ∧
      IsPureSig 3 compactSigThree ∧ IsPureSig 4 splitSigFour :=
  ⟨rfl, rfl, by decide, by decide⟩
/-- Ground verification of Lorentzian signature rank and split signature index. -/
theorem lorentz_and_split_grounds :
    IsPureSig 3 lorentzSigThree ∧ sigRank splitSigFour = 4 ∧ sigIndex lorentzSigThree = 1 :=
  ⟨by decide, by decide, by decide⟩
/-- Finite set of all pure inner form signatures of a given unitary rank. -/
def pureFormSet (m : ℕ) : Finset PureSig :=
  (Finset.antidiagonal m).map ⟨fun pq => { pos := pq.1, neg := pq.2 },
    fun _ _ h => Prod.ext (congrArg PureSig.pos h) (congrArg PureSig.neg h)⟩
/-- Characterization of membership in the finite set of pure inner form signatures. -/
@[scoped simp] theorem mem_pure_form_set_iff (m : ℕ) (S : PureSig) :
    S ∈ pureFormSet m ↔ IsPureSig m S := by
  unfold pureFormSet IsPureSig
  simp only [Finset.mem_map, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, hmk⟩
    cases hmk
    exact hpq
  · intro hS
    refine ⟨(S.pos, S.neg), hS, ?_⟩
    cases S
    rfl
/-- The number of pure inner form signatures of rank m equals m plus one. -/
theorem card_pure_form_set (m : ℕ) : (pureFormSet m).card = m + 1 := by
  unfold pureFormSet
  rw [Finset.card_map, Finset.Nat.card_antidiagonal]
/-- Binomial sum across all pure inner form signatures of rank m equals two to the m. -/
theorem sum_pure_forms_choose (m : ℕ) : ∑ S ∈ pureFormSet m, m.choose S.pos = 2 ^ m := by
  unfold pureFormSet
  rw [Finset.sum_map]
  change ∑ x ∈ Finset.antidiagonal m, m.choose x.1 = 2 ^ m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p _ => m.choose p) m]
  exact Nat.sum_range_choose m

/-! ### Regular Shifted Harish-Chandra Parameters and Weyl Chambers -/

/-- Shifted Harish-Chandra parameter for discrete series of real unitary groups of rank m. -/
structure HarishParam (m : ℕ) where
  /-- Shifted integer weight coordinates in the dominant Weyl chamber. -/
  weight : Fin m → ℤ
  /-- Parity shift determining integral versus half-integral Harish-Chandra exponents. -/
  shift : ℤ
/-- Extensionality for shifted Harish-Chandra parameters. -/
@[scoped ext] theorem harish_param_ext {m : ℕ} {P₁ P₂ : HarishParam m}
    (hw : P₁.weight = P₂.weight) (hs : P₁.shift = P₂.shift) : P₁ = P₂ :=
  match P₁, P₂, hw, hs with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Doubled Harish-Chandra spectral exponent of the i-th coordinate. -/
def spectralExp {m : ℕ} (P : HarishParam m) (i : Fin m) : ℤ := 2 * P.weight i + P.shift
/-- Evaluation of the doubled spectral exponent on an explicit parameter constructor. -/
@[scoped simp] theorem spectral_exp_mk {m : ℕ} (w : Fin m → ℤ) (s : ℤ) (i : Fin m) :
    spectralExp { weight := w, shift := s } i = 2 * w i + s := rfl
/-- Real Weyl chamber root-wall functional between two spectral coordinates. -/
def realWallGap {m : ℕ} (P : HarishParam m) (i j : Fin m) : ℝ :=
  (spectralExp P i : ℝ) - (spectralExp P j : ℝ)
/-- Complex Weyl group permutation action on shifted Harish-Chandra parameters. -/
def weylAct {m : ℕ} (w : Equiv.Perm (Fin m)) (P : HarishParam m) : HarishParam m :=
  { weight := fun i => P.weight (w.symm i), shift := P.shift }
/-- Trivial Weyl permutation acts as the identity on Harish-Chandra parameters. -/
@[scoped simp] theorem weyl_act_one {m : ℕ} (P : HarishParam m) : weylAct 1 P = P := rfl
/-- Composition law for the Weyl group action on Harish-Chandra parameters. -/
theorem weyl_act_mul {m : ℕ} (u v : Equiv.Perm (Fin m)) (P : HarishParam m) :
    weylAct (u * v) P = weylAct u (weylAct v P) :=
  harish_param_ext (funext fun _ => rfl) rfl
/-- Regularity predicate requiring positive rank, strict antitonicity, and rank-shift parity. -/
def IsRegular {m : ℕ} (P : HarishParam m) : Prop :=
  1 ≤ m ∧ StrictAnti P.weight ∧ (P.shift - ((m : ℤ) - 1)) % 2 = 0
/-- Doubled spectral exponents of a regular Harish-Chandra parameter are strictly decreasing. -/
theorem strict_anti_spectral {m : ℕ} {P : HarishParam m} (hP : IsRegular P) :
    StrictAnti (spectralExp P) := by
  intro i j hij
  have hw : P.weight j < P.weight i := hP.2.1 hij
  unfold spectralExp
  omega
/-- Every doubled spectral exponent of a regular parameter has parity congruent to m minus one. -/
theorem spectral_exp_parity {m : ℕ} {P : HarishParam m} (hP : IsRegular P) (i : Fin m) :
    (spectralExp P i - ((m : ℤ) - 1)) % 2 = 0 := by
  have hs : (P.shift - ((m : ℤ) - 1)) % 2 = 0 := hP.2.2
  unfold spectralExp
  omega
/-- Positive real Weyl chamber wall separation on ordered coordinate pairs. -/
theorem real_wall_gap_pos {m : ℕ} {P : HarishParam m} (hP : IsRegular P)
    {i j : Fin m} (hij : i < j) : 0 < realWallGap P i j := by
  have hlt : (spectralExp P j : ℝ) < (spectralExp P i : ℝ) :=
    Int.cast_lt.mpr (strict_anti_spectral hP hij)
  unfold realWallGap
  linarith
/-- Non-vanishing of real Weyl chamber walls away from the root hyperplanes. -/
theorem real_wall_gap_ne_zero {m : ℕ} {P : HarishParam m} (hP : IsRegular P)
    {i j : Fin m} (hij : i ≠ j) : realWallGap P i j ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ne_of_gt (real_wall_gap_pos hP hlt)
  · intro hzero
    have hpos : 0 < realWallGap P j i := real_wall_gap_pos hP hgt
    unfold realWallGap at hzero hpos
    linarith
private theorem strict_mono_fin_id_le {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ (k : ℕ) (hk : k < m), k ≤ (f ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have ih : k ≤ (f ⟨k, hk'⟩).val := strict_mono_fin_id_le hf k hk'
    have hstep : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega
/-- Uniqueness of the dominant regular Weyl chamber representative under permutations. -/
theorem weyl_act_eq_one_of_regular {m : ℕ} {P : HarishParam m} {w : Equiv.Perm (Fin m)}
    (hP : IsRegular P) (hwP : IsRegular (weylAct w P)) : w = 1 := by
  have hMonoSymm : StrictMono w.symm := by
    intro i j hij
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · exact (ne_of_lt hij) (w.symm.injective heq.symm)
    · exact lt_irrefl _ (lt_trans (hP.2.1 hlt) (hwP.2.1 hij))
  have hMonoW : StrictMono w := by
    intro i j hij
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · exact (ne_of_lt hij) (w.injective heq.symm)
    · have hback : w.symm (w j) < w.symm (w i) := hMonoSymm hlt
      simp only [Equiv.symm_apply_apply] at hback
      exact lt_irrefl _ (lt_trans hij hback)
  ext i
  have hle1 : i.val ≤ (w i).val := strict_mono_fin_id_le hMonoW i.val i.isLt
  have hle2 : (w i).val ≤ (w.symm (w i)).val :=
    strict_mono_fin_id_le hMonoSymm (w i).val (w i).isLt
  simp only [Equiv.symm_apply_apply, Equiv.Perm.one_apply] at hle2 ⊢
  omega
/-- Concrete regular Harish-Chandra parameter of rank two with half-integral shift. -/
def regParamTwo : HarishParam 2 := { weight := ![3, 0], shift := 1 }
/-- Concrete regular Harish-Chandra parameter of rank three with integral shift. -/
def regParamThree : HarishParam 3 := { weight := ![4, 1, -2], shift := 0 }
/-- Concrete regular Harish-Chandra parameter of rank four with half-integral shift. -/
def regParamFour : HarishParam 4 := { weight := ![5, 2, -1, -3], shift := 1 }
/-- Ground verification of coordinates, shifts, spectral exponents, and regularity. -/
theorem reg_param_ground_checks : regParamTwo.weight 0 = 3 ∧ regParamTwo.shift = 1 ∧
      IsRegular regParamTwo ∧ IsRegular regParamThree :=
  ⟨rfl, rfl, ⟨by omega, by decide, by decide⟩, ⟨by omega, by decide, by decide⟩⟩
/-- Ground verification of rank-four regularity and spectral exponent evaluation. -/
theorem reg_param_four_grounds :
    IsRegular regParamFour ∧ spectralExp regParamThree 0 = 8 ∧ spectralExp regParamFour 3 = -5 :=
  ⟨⟨by omega, by decide, by decide⟩, by decide, by decide⟩

/-! ### Vogan L-Packet Members, Chamber Signs, Hermitian Gram Matrices, and Packet Counting -/

/-- Discrete-series Vogan L-packet member indexed by compact versus non-compact chamber signs. -/
structure PacketMember (m : ℕ) where
  /-- Boolean chamber indicator assigning true to positive compact roots and false to negative. -/
  chamber : Fin m → Bool
/-- Extensionality for discrete-series Vogan packet members. -/
@[scoped ext] theorem packet_member_ext {m : ℕ} {π₁ π₂ : PacketMember m}
    (hc : π₁.chamber = π₂.chamber) : π₁ = π₂ :=
  match π₁, π₂, hc with | ⟨_⟩, ⟨_⟩, rfl => rfl
/-- Canonical equivalence between Vogan packet members and Boolean chamber tuples. -/
def memberEquiv (m : ℕ) : PacketMember m ≃ (Fin m → Bool) :=
  ⟨PacketMember.chamber, PacketMember.mk, fun _ => rfl, fun _ => rfl⟩
/-- Evaluation of the chamber equivalence on a Vogan packet member. -/
@[scoped simp]
theorem member_equiv_apply {m : ℕ} (π : PacketMember m) : memberEquiv m π = π.chamber := rfl
/-- Decidable equality on discrete-series Vogan packet members. -/
scoped instance instEqMember (m : ℕ) : DecidableEq (PacketMember m) := (memberEquiv m).decidableEq
/-- Finite type instance on discrete-series Vogan packet members of rank m. -/
scoped instance instFintypeMember (m : ℕ) : Fintype (PacketMember m) :=
  Fintype.ofEquiv (Fin m → Bool) (memberEquiv m).symm
/-- Total cardinality of the discrete-series Vogan L-packet across all pure inner forms is 2^m. -/
theorem card_vogan_packet (m : ℕ) : Fintype.card (PacketMember m) = 2 ^ m := by
  rw [Fintype.card_congr (memberEquiv m), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
/-- Chamber sign vector taking values in {1, -1} attached to a Vogan packet member. -/
def signVec {m : ℕ} (π : PacketMember m) (i : Fin m) : ℤ := if π.chamber i then 1 else -1
/-- Predicate characterizing integer tuples whose entries lie in {1, -1}. -/
def IsSignVec (m : ℕ) (ε : Fin m → ℤ) : Prop := ∀ i : Fin m, ε i = 1 ∨ ε i = -1
/-- Reconstruction of a Vogan packet member from an integer sign vector. -/
def memberOfSign {m : ℕ} (ε : Fin m → ℤ) : PacketMember m :=
  { chamber := fun i => decide (ε i = 1) }
/-- Evaluation of the chamber sign vector on an explicit packet member constructor. -/
@[scoped simp] theorem sign_vec_mk {m : ℕ} (c : Fin m → Bool) (i : Fin m) :
    signVec { chamber := c } i = if c i then 1 else -1 := rfl
/-- Every Vogan packet member has chamber signs in {1, -1} whose squares equal one. -/
theorem is_sign_vec_and_sq {m : ℕ} (π : PacketMember m) (i : Fin m) :
    IsSignVec m (signVec π) ∧ signVec π i * signVec π i = 1 := by
  have hvec : IsSignVec m (signVec π) := by
    intro k
    unfold signVec
    cases π.chamber k
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hvec, ?_⟩
  rcases hvec i with h1 | hm1
  · simp [h1]
  · simp [hm1]
/-- Round-trip identity reconstructing a Vogan packet member from its chamber sign vector. -/
@[scoped simp] theorem member_of_sign_vec {m : ℕ} (π : PacketMember m) :
    memberOfSign (signVec π) = π := by
  refine packet_member_ext (funext fun i => ?_)
  rcases hb : π.chamber i with _ | _
  · simp [memberOfSign, signVec, hb]
  · simp [memberOfSign, signVec, hb]
/-- Round-trip identity evaluating the chamber sign vector of a reconstructed packet member. -/
theorem sign_vec_member_of_sign {m : ℕ} {ε : Fin m → ℤ} (hε : IsSignVec m ε) :
    signVec (memberOfSign ε) = ε := by
  funext i
  rcases hε i with h1 | hm1
  · simp [memberOfSign, signVec, h1]
  · simp [memberOfSign, signVec, hm1]
/-- Injectivity of the chamber sign vector map on Vogan packet members. -/
theorem sign_vec_injective (m : ℕ) : Function.Injective (@signVec m) := by
  intro π₁ π₂ h
  simpa only [member_of_sign_vec] using congrArg memberOfSign h
/-- Number of positive compact coordinates of a Vogan packet member. -/
def posCount {m : ℕ} (π : PacketMember m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => π.chamber i = true)).card
/-- Number of negative non-compact coordinates of a Vogan packet member. -/
def negCount {m : ℕ} (π : PacketMember m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => π.chamber i = false)).card
/-- Pure inner form signature associated with a discrete-series Vogan packet member. -/
def memberSig {m : ℕ} (π : PacketMember m) : PureSig := { pos := posCount π, neg := negCount π }
/-- Dual Vogan packet member under negation of the Hermitian form. -/
def dualMember {m : ℕ} (π : PacketMember m) : PacketMember m :=
  { chamber := fun i => !π.chamber i }
/-- Dualizing a packet member is involutive and negates every chamber sign coordinate. -/
theorem dual_member_involutive_sign {m : ℕ} (π : PacketMember m) (i : Fin m) :
    dualMember (dualMember π) = π ∧ signVec (dualMember π) i = -signVec π i := by
  refine ⟨packet_member_ext (funext fun k => Bool.not_not (π.chamber k)), ?_⟩
  unfold dualMember signVec
  rcases hb : π.chamber i with _ | _
  · simp [hb]
  · simp [hb]
/-- Positive and negative coordinate counts of a Vogan packet member sum to the rank m. -/
theorem pos_add_neg_count {m : ℕ} (π : PacketMember m) : posCount π + negCount π = m := by
  unfold posCount negCount
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => π.chamber i = true))
        (Finset.univ.filter (fun i : Fin m => π.chamber i = false)) := by
    rw [Finset.disjoint_filter]
    intro i _ ht hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : Finset.univ.filter (fun i : Fin m => π.chamber i = true) ∪
          Finset.univ.filter (fun i : Fin m => π.chamber i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases π.chamber i
    · simp
    · simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]
/-- Every Vogan packet member has a valid pure signature that conjugates under duality. -/
theorem member_sig_pure_and_dual {m : ℕ} (π : PacketMember m) :
    IsPureSig m (memberSig π) ∧ memberSig (dualMember π) = sigSwap (memberSig π) := by
  refine ⟨pos_add_neg_count π, pure_sig_ext ?_ ?_⟩
  · dsimp only [memberSig, sigSwap, posCount, negCount, dualMember]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  · dsimp only [memberSig, sigSwap, posCount, negCount, dualMember]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
/-- Sum of the chamber sign vector equals the signed Hermitian index of the packet member. -/
theorem sum_sign_vec_eq_index {m : ℕ} (π : PacketMember m) :
    ∑ i : Fin m, signVec π i = sigIndex (memberSig π) := by
  unfold sigIndex memberSig posCount negCount
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases hb : π.chamber i with _ | _
  · simp [signVec, hb]
  · simp [signVec, hb]
private theorem ite_true_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  split_ifs
  rfl
private theorem ite_false_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬c) :
    (if c then a else b) = b := by
  split_ifs
  rfl
private theorem prod_sign_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∏ x : α, if p x then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (Finset.univ.filter p).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have h1 : (∏ x ∈ Finset.univ.filter p, if p x then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (Finset.univ.filter p).card := by
    rw [Finset.prod_congr rfl (fun x hx => ite_true_of (Finset.mem_filter.mp hx).2)]
    exact Finset.prod_const (-1 : ℤ)
  have h2 : (∏ x ∈ Finset.univ.filter (fun x => ¬p x), if p x then (-1 : ℤ) else 1) = 1 :=
    Finset.prod_eq_one (fun x hx => ite_false_of (Finset.mem_filter.mp hx).2)
  rw [h1, h2, mul_one]
/-- Complex diagonal Hermitian Gram matrix attached to a Vogan packet member. -/
def chamberGram {m : ℕ} (π : PacketMember m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i => (signVec π i : ℂ))
/-- Involutive square, trace index, and Kottwitz determinant sign of the chamber Gram matrix. -/
theorem chamber_gram_invariants {m : ℕ} (π : PacketMember m) : chamberGram π * chamberGram π = 1 ∧
      Matrix.trace (chamberGram π) = (sigIndex (memberSig π) : ℂ) ∧
      (chamberGram π).det = (-1 : ℂ) ^ negCount π := by
  refine ⟨?_, ?_, ?_⟩
  · unfold chamberGram
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin m => (signVec π i : ℂ) * (signVec π i : ℂ)) = fun _ => (1 : ℂ) := by
      funext i
      exact_mod_cast (is_sign_vec_and_sq π i).2
    rw [hdiag, Matrix.diagonal_one]
  · unfold chamberGram
    rw [Matrix.trace_diagonal]
    exact_mod_cast sum_sign_vec_eq_index π
  · unfold chamberGram negCount
    rw [Matrix.det_diagonal]
    have hZ : (∏ i : Fin m, signVec π i) = (-1 : ℤ) ^
        (Finset.univ.filter (fun i : Fin m => π.chamber i = false)).card := by
      rw [← prod_sign_ite (fun i : Fin m => π.chamber i = false)]
      apply Finset.prod_congr rfl
      intro i _
      unfold signVec
      cases π.chamber i
      · rfl
      · rfl
    exact_mod_cast hZ
/-- Non-degeneracy of the chamber Hermitian Gram matrix determinant as a multiplicative unit. -/
theorem is_unit_det_gram {m : ℕ} (π : PacketMember m) : IsUnit (chamberGram π).det := by
  rw [(chamber_gram_invariants π).2.2]
  exact IsUnit.pow _ isUnit_one.neg
/-- Fixed-signature L-packet slice of discrete series attached to a pure inner form U(p, q). -/
def sigSlice (m : ℕ) (S : PureSig) : Finset (PacketMember m) :=
  Finset.univ.filter (fun π : PacketMember m => memberSig π = S)
/-- Characterization of membership in a fixed-signature discrete-series L-packet slice. -/
@[scoped simp] theorem mem_sig_slice_iff (m : ℕ) (S : PureSig) (π : PacketMember m) :
    π ∈ sigSlice m S ↔ memberSig π = S := by
  unfold sigSlice
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
/-- Each fixed-signature L-packet slice on U(p, q) has binomial cardinality m choose p. -/
theorem card_sig_slice_choose {m : ℕ} {S : PureSig} (hS : IsPureSig m S) :
    (sigSlice m S).card = m.choose S.pos := by
  have hbij : (sigSlice m S).card = ((Finset.univ : Finset (Fin m)).powersetCard S.pos).card := by
    apply Finset.card_bij (fun π _ => Finset.univ.filter (fun i : Fin m => π.chamber i = true))
    · intro π hπ
      rw [mem_sig_slice_iff] at hπ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, congrArg PureSig.pos hπ⟩
    · intro π₁ _ π₂ _ heq
      apply packet_member_ext
      funext i
      have hmem : i ∈ Finset.univ.filter (fun k : Fin m => π₁.chamber k = true) ↔
            i ∈ Finset.univ.filter (fun k : Fin m => π₂.chamber k = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      let π : PacketMember m := { chamber := fun i => decide (i ∈ A) }
      have hfilter : Finset.univ.filter (fun i : Fin m => π.chamber i = true) = A := by
        ext i
        simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      refine ⟨π, ?_, hfilter⟩
      rw [mem_sig_slice_iff]
      apply eq_of_pure_sig_eq_pos (member_sig_pure_and_dual π).1 hS
      unfold memberSig posCount
      simp only [hfilter, hA.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- Exact decomposition of the Vogan packet cardinality across all pure inner forms. -/
theorem sum_pure_forms_slice_card (m : ℕ) :
    ∑ S ∈ pureFormSet m, (sigSlice m S).card = Fintype.card (PacketMember m) := by
  calc
    ∑ S ∈ pureFormSet m, (sigSlice m S).card = ∑ S ∈ pureFormSet m, m.choose S.pos := by
      apply Finset.sum_congr rfl
      intro S hS
      exact card_sig_slice_choose ((mem_pure_form_set_iff m S).mp hS)
    _ = 2 ^ m := sum_pure_forms_choose m
    _ = Fintype.card (PacketMember m) := (card_vogan_packet m).symm
/-- Holomorphic-type non-constant Vogan packet member of rank three on U(2, 1). -/
def holoMember : PacketMember 3 := { chamber := ![true, false, true] }
/-- Generic Whittaker-type alternating Vogan packet member of rank four on U(2, 2). -/
def whittakerFour : PacketMember 4 := { chamber := ![true, false, true, false] }
/-- Concrete alternating integer sign vector of rank three. -/
def altSignThree : Fin 3 → ℤ := ![1, -1, 1]
/-- Concrete indefinite integer sign vector of rank four. -/
def mixedSignFour : Fin 4 → ℤ := ![-1, 1, 1, -1]
/-- Ground evaluation of chamber coordinates, counts, and signatures on concrete members. -/
theorem packet_member_grounds : holoMember.chamber 1 = false ∧ posCount holoMember = 2 ∧
      negCount whittakerFour = 2 ∧ memberSig whittakerFour = splitSigFour :=
  ⟨rfl, by decide, by decide, by decide⟩
/-- Ground verification of integer sign vectors and packet-member reconstruction. -/
theorem is_sign_vec_grounds : IsSignVec 3 altSignThree ∧ IsSignVec 4 mixedSignFour ∧
      memberOfSign altSignThree = holoMember := by
  unfold IsSignVec
  exact ⟨by decide, by decide, by decide⟩
/-- Direct ground witness for the rank-three alternating sign vector predicate. -/
theorem is_sign_alt_three : IsSignVec 3 altSignThree := is_sign_vec_grounds.1

/-! ### Corank-One Relevant Pure Inner Forms and Disjoint Spectral Walls -/

/-- Pair of pure inner form signatures for a corank-one unitary restriction problem. -/
structure RelevantForms where
  /-- Ambient higher-rank pure inner form signature of rank n + 1. -/
  hiSig : PureSig
  /-- Embedded lower-rank pure inner form signature of rank n. -/
  loSig : PureSig
/-- Extensionality for corank-one pure inner form signature pairs. -/
@[scoped ext] theorem relevant_forms_ext {R₁ R₂ : RelevantForms}
    (hh : R₁.hiSig = R₂.hiSig) (hl : R₁.loSig = R₂.loSig) : R₁ = R₂ :=
  match R₁, R₂, hh, hl with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Decidable equality on corank-one pure inner form signature pairs. -/
scoped instance instEqForms : DecidableEq RelevantForms := fun R₁ R₂ =>
  if hh : R₁.hiSig = R₂.hiSig then
    if hl : R₁.loSig = R₂.loSig then isTrue (relevant_forms_ext hh hl)
    else isFalse (fun h => hl (congrArg RelevantForms.loSig h))
  else isFalse (fun h => hh (congrArg RelevantForms.hiSig h))
/-- Corank-one Hermitian embedding step adding either a positive or a negative line. -/
def IsStepSig (S₁ S₀ : PureSig) : Prop :=
  (S₁.pos = S₀.pos + 1 ∧ S₁.neg = S₀.neg) ∨ (S₁.pos = S₀.pos ∧ S₁.neg = S₀.neg + 1)
/-- Decidability of the corank-one Hermitian embedding step relation. -/
scoped instance instDecStep (S₁ S₀ : PureSig) : Decidable (IsStepSig S₁ S₀) :=
  inferInstanceAs (Decidable ((S₁.pos = S₀.pos + 1 ∧ S₁.neg = S₀.neg) ∨
    (S₁.pos = S₀.pos ∧ S₁.neg = S₀.neg + 1)))
/-- Positive-definite orthogonal line embedding condition between ranks n + 1 and n. -/
def IsPosStep (n : ℕ) (R : RelevantForms) : Prop :=
  IsPureSig n R.loSig ∧ R.hiSig.pos = R.loSig.pos + 1 ∧ R.hiSig.neg = R.loSig.neg
/-- Negative-definite orthogonal line embedding condition between ranks n + 1 and n. -/
def IsNegStep (n : ℕ) (R : RelevantForms) : Prop :=
  IsPureSig n R.loSig ∧ R.hiSig.pos = R.loSig.pos ∧ R.hiSig.neg = R.loSig.neg + 1
/-- Relevance condition for a pair of pure inner forms of ranks n + 1 and n. -/
def IsRelPair (n : ℕ) (R : RelevantForms) : Prop :=
  IsPureSig (n + 1) R.hiSig ∧ IsPureSig n R.loSig ∧ IsStepSig R.hiSig R.loSig
/-- Positive-definite and negative-definite corank-one steps are mutually exclusive. -/
theorem not_pos_and_neg_step {n : ℕ} {R : RelevantForms}
    (hpos : IsPosStep n R) (hneg : IsNegStep n R) : False := by
  have hp1 : R.hiSig.pos = R.loSig.pos + 1 := hpos.2.1
  have hp2 : R.hiSig.pos = R.loSig.pos := hneg.2.1
  omega
/-- Equivalence between corank-one relevance and positive or negative line embedding. -/
theorem is_rel_pair_iff_pos_or_neg (n : ℕ) (R : RelevantForms) :
    IsRelPair n R ↔ IsPosStep n R ∨ IsNegStep n R := by
  unfold IsRelPair IsPosStep IsNegStep IsStepSig IsPureSig
  constructor
  · rintro ⟨_, hlo, ⟨hp, hn⟩ | ⟨hp, hn⟩⟩
    · exact Or.inl ⟨hlo, hp, hn⟩
    · exact Or.inr ⟨hlo, hp, hn⟩
  · rintro (⟨hlo, hp, hn⟩ | ⟨hlo, hp, hn⟩)
    · exact ⟨by omega, hlo, Or.inl ⟨hp, hn⟩⟩
    · exact ⟨by omega, hlo, Or.inr ⟨hp, hn⟩⟩
/-- Finite set of positive-line relevant pure-inner-form signature pairs of corank one. -/
def posLineSet (n : ℕ) : Finset RelevantForms := (pureFormSet n).map
    ⟨fun S => { hiSig := { pos := S.pos + 1, neg := S.neg }, loSig := S },
      fun _ _ h => congrArg RelevantForms.loSig h⟩
/-- Finite set of negative-line relevant pure-inner-form signature pairs of corank one. -/
def negLineSet (n : ℕ) : Finset RelevantForms := (pureFormSet n).map
    ⟨fun S => { hiSig := { pos := S.pos, neg := S.neg + 1 }, loSig := S },
      fun _ _ h => congrArg RelevantForms.loSig h⟩
/-- Complete finite set of all relevant corank-one pure-inner-form signature pairs. -/
def relevantSet (n : ℕ) : Finset RelevantForms := posLineSet n ∪ negLineSet n
/-- Membership characterization for positive-line relevant signature pairs. -/
@[scoped simp] theorem mem_pos_line_set_iff (n : ℕ) (R : RelevantForms) :
    R ∈ posLineSet n ↔ IsPosStep n R := by
  unfold posLineSet IsPosStep
  simp only [Finset.mem_map, mem_pure_form_set_iff]
  constructor
  · rintro ⟨S, hS, hmk⟩
    cases hmk
    exact ⟨hS, rfl, rfl⟩
  · rintro ⟨hlo, hp, hn⟩
    exact ⟨R.loSig, hlo, relevant_forms_ext (pure_sig_ext hp.symm hn.symm) rfl⟩
/-- Membership characterization for negative-line relevant signature pairs. -/
@[scoped simp] theorem mem_neg_line_set_iff (n : ℕ) (R : RelevantForms) :
    R ∈ negLineSet n ↔ IsNegStep n R := by
  unfold negLineSet IsNegStep
  simp only [Finset.mem_map, mem_pure_form_set_iff]
  constructor
  · rintro ⟨S, hS, hmk⟩
    cases hmk
    exact ⟨hS, rfl, rfl⟩
  · rintro ⟨hlo, hp, hn⟩
    exact ⟨R.loSig, hlo, relevant_forms_ext (pure_sig_ext hp.symm hn.symm) rfl⟩
/-- Membership characterization for all corank-one relevant pure-inner-form pairs. -/
@[scoped simp] theorem mem_relevant_set_iff (n : ℕ) (R : RelevantForms) :
    R ∈ relevantSet n ↔ IsRelPair n R := by
  unfold relevantSet
  rw [Finset.mem_union, mem_pos_line_set_iff, mem_neg_line_set_iff, is_rel_pair_iff_pos_or_neg]
/-- Exact counts of positive-line, negative-line, and total relevant pure-inner-form pairs. -/
theorem card_relevant_form_sets (n : ℕ) :
    (posLineSet n).card = n + 1 ∧ (negLineSet n).card = n + 1 ∧
      (relevantSet n).card = 2 * (n + 1) := by
  have hpos : (posLineSet n).card = n + 1 := by
    unfold posLineSet
    rw [Finset.card_map, card_pure_form_set]
  have hneg : (negLineSet n).card = n + 1 := by
    unfold negLineSet
    rw [Finset.card_map, card_pure_form_set]
  have hdisj : Disjoint (posLineSet n) (negLineSet n) := by
    rw [Finset.disjoint_left]
    intro R hp hn
    exact not_pos_and_neg_step ((mem_pos_line_set_iff n R).mp hp)
      ((mem_neg_line_set_iff n R).mp hn)
  refine ⟨hpos, hneg, ?_⟩
  unfold relevantSet
  rw [Finset.card_union_of_disjoint hdisj, hpos, hneg]
  ring
/-- Concrete compact positive-line relevant signature pair of ranks three and two. -/
def compactForms : RelevantForms :=
  { hiSig := { pos := 3, neg := 0 }, loSig := { pos := 2, neg := 0 } }
/-- Concrete Lorentzian positive-line relevant signature pair of ranks three and two. -/
def lorentzForms : RelevantForms :=
  { hiSig := { pos := 2, neg := 1 }, loSig := { pos := 1, neg := 1 } }
/-- Concrete split negative-line relevant signature pair of ranks four and three. -/
def negForms : RelevantForms :=
  { hiSig := { pos := 2, neg := 2 }, loSig := { pos := 2, neg := 1 } }
/-- Concrete deep negative-line relevant signature pair of ranks four and three. -/
def deepNegForms : RelevantForms :=
  { hiSig := { pos := 1, neg := 3 }, loSig := { pos := 1, neg := 2 } }
/-- Ground verification of positive-line and negative-line relevant signature pairs. -/
theorem relevant_forms_grounds : compactForms.hiSig.pos = 3 ∧ lorentzForms.loSig.neg = 1 ∧
      IsPosStep 2 compactForms ∧ IsPosStep 2 lorentzForms :=
  ⟨rfl, rfl, ⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩⟩
/-- Ground verification of negative-line steps and full relevance on rank-(4, 3) pairs. -/
theorem neg_forms_grounds : IsNegStep 3 negForms ∧ IsNegStep 3 deepNegForms ∧
      IsRelPair 2 compactForms ∧ IsRelPair 3 negForms :=
  ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
/-- Ground verification of Hermitian step relation on concrete signatures. -/
theorem is_step_sig_grounds : IsStepSig compactForms.hiSig compactForms.loSig ∧
      IsStepSig negForms.hiSig negForms.loSig ∧ ¬IsStepSig compactSigThree lorentzSigThree :=
  ⟨by decide, by decide, by decide⟩

/-- Corank-one pair of shifted Harish-Chandra parameters of ranks n + 1 and n. -/
structure CorankPair (n : ℕ) where
  /-- Ambient Harish-Chandra parameter of rank n + 1. -/
  hiParam : HarishParam (n + 1)
  /-- Embedded Harish-Chandra parameter of rank n. -/
  loParam : HarishParam n
/-- Extensionality for corank-one Harish-Chandra parameter pairs. -/
@[scoped ext] theorem corank_pair_ext {n : ℕ} {P₁ P₂ : CorankPair n}
    (hh : P₁.hiParam = P₂.hiParam) (hl : P₁.loParam = P₂.loParam) : P₁ = P₂ :=
  match P₁, P₂, hh, hl with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Joint regularity predicate for a corank-one pair of Harish-Chandra parameters. -/
def IsRegPair {n : ℕ} (P : CorankPair n) : Prop := IsRegular P.hiParam ∧ IsRegular P.loParam
/-- Disjoint wall condition requiring every ambient spectral exponent to miss lower walls. -/
def IsWallFree {n : ℕ} (P : CorankPair n) : Prop :=
  ∀ (i : Fin (n + 1)) (j : Fin n), spectralExp P.hiParam i ≠ spectralExp P.loParam j
/-- Odd-even shifted-integer wall non-vanishing 2 a_i + 1 ≠ 2 b_j on unit-shift pairs. -/
theorem shifted_wall_ne_even {n : ℕ} {P : CorankPair n}
    (h₁ : P.hiParam.shift = 1) (h₀ : P.loParam.shift = 0) :
    IsWallFree P ∧ ∀ (i : Fin (n + 1)) (j : Fin n),
      2 * P.hiParam.weight i + 1 ≠ 2 * P.loParam.weight j := by
  refine ⟨fun i j => ?_, fun _ _ => by omega⟩
  unfold spectralExp
  omega
/-- Opposite parity of regular corank-one unitary parameters forces disjoint chamber walls. -/
theorem wall_free_of_reg_pair {n : ℕ} {P : CorankPair n} (hP : IsRegPair P) : IsWallFree P := by
  intro i j heq
  have h1 := spectral_exp_parity hP.1 i
  have h0 := spectral_exp_parity hP.2 j
  push_cast at h1
  omega

/-! ### He and Beuzart-Plessis Combinatorial Sign Alternation and Merged-Rank Bijection -/
/-- Count of lower-rank spectral exponents strictly exceeding the i-th upper exponent. -/
def upperCrossHi {n : ℕ} (P : CorankPair n) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => spectralExp P.hiParam i < spectralExp P.loParam j)).card
/-- Count of upper-rank spectral exponents strictly exceeding the j-th lower exponent. -/
def upperCrossLo {n : ℕ} (P : CorankPair n) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n + 1) =>
    spectralExp P.loParam j < spectralExp P.hiParam i)).card
/-- Total spectral inversion count of index pairs where the upper exponent is smaller. -/
def inversionCnt {n : ℕ} (P : CorankPair n) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin n)).filter
    (fun ij => spectralExp P.hiParam ij.1 < spectralExp P.loParam ij.2)).card
/-- Rowwise decomposition and complementary sum law for corank-one spectral crossings. -/
theorem inversion_cnt_sum_laws {n : ℕ} {P : CorankPair n} (hD : IsWallFree P) :
    inversionCnt P = ∑ i : Fin (n + 1), upperCrossHi P i ∧
      inversionCnt P + ∑ j : Fin n, upperCrossLo P j = (n + 1) * n := by
  have hrow : inversionCnt P = ∑ i : Fin (n + 1), upperCrossHi P i := by
    unfold inversionCnt upperCrossHi
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  refine ⟨hrow, ?_⟩
  rw [hrow]
  unfold upperCrossHi upperCrossLo
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  trans ∑ _i : Fin (n + 1), ∑ _j : Fin n, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_or_gt_of_ne (hD i j) with hlt | hgt
    · have hnot : ¬(spectralExp P.loParam j < spectralExp P.hiParam i) := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceIte, add_zero]
    · have hnot : ¬(spectralExp P.hiParam i < spectralExp P.loParam j) := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceIte, zero_add]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
/-- Pairwise Archimedean symplectic root-number factor attached to spectral wall (i, j). -/
def pairRootSign {n : ℕ} (P : CorankPair n) (i : Fin (n + 1)) (j : Fin n) : ℤ :=
  if spectralExp P.hiParam i < spectralExp P.loParam j then -1 else 1
/-- Complementary lower-rank wall sign attached to spectral wall (j, i). -/
def dualWallSign {n : ℕ} (P : CorankPair n) (j : Fin n) (i : Fin (n + 1)) : ℤ :=
  if spectralExp P.loParam j < spectralExp P.hiParam i then -1 else 1
/-- Global symplectic local root number ε(1/2, φ₁ ⊗ φ₀∨) = (-1)^{inversionCnt}. -/
def globalRoot {n : ℕ} (P : CorankPair n) : ℤ := (-1 : ℤ) ^ inversionCnt P
/-- Row, column, and global product formulas for pairwise symplectic root-number signs. -/
theorem prod_root_sign_formulas {n : ℕ} (P : CorankPair n) :
    (∀ i : Fin (n + 1), (∏ k : Fin n, pairRootSign P i k) = (-1 : ℤ) ^ upperCrossHi P i) ∧
      (∀ j : Fin n, (∏ k : Fin (n + 1), dualWallSign P j k) = (-1 : ℤ) ^ upperCrossLo P j) ∧
      (∏ r : Fin (n + 1), ∏ s : Fin n, pairRootSign P r s) = globalRoot P := by
  have hhi : ∀ r : Fin (n + 1), (∏ s : Fin n, pairRootSign P r s) = (-1 : ℤ) ^ upperCrossHi P r :=
    fun r => prod_sign_ite (fun s : Fin n => spectralExp P.hiParam r < spectralExp P.loParam s)
  have hlo : ∀ j : Fin n, (∏ k : Fin (n + 1), dualWallSign P j k) = (-1 : ℤ) ^ upperCrossLo P j :=
    fun j =>
      prod_sign_ite (fun k : Fin (n + 1) => spectralExp P.loParam j < spectralExp P.hiParam k)
  refine ⟨hhi, hlo, ?_⟩
  calc
    (∏ r : Fin (n + 1), ∏ s : Fin n, pairRootSign P r s) =
        ∏ r : Fin (n + 1), (-1 : ℤ) ^ upperCrossHi P r :=
      Finset.prod_congr rfl (fun r _ => hhi r)
    _ = (-1 : ℤ) ^ (∑ r : Fin (n + 1), upperCrossHi P r) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = globalRoot P := by
      unfold globalRoot inversionCnt upperCrossHi
      simp only [Finset.card_filter]
      rw [Fintype.sum_prod_type]
/-- Distinguished upper chamber sign vector determined by GGP root-number alternation. -/
def ggpSignHi {n : ℕ} (P : CorankPair n) (i : Fin (n + 1)) : ℤ :=
  (-1 : ℤ) ^ (i.val + upperCrossHi P i)
/-- Distinguished lower chamber sign vector determined by GGP root-number alternation. -/
def ggpSignLo {n : ℕ} (P : CorankPair n) (j : Fin n) : ℤ :=
  (-1 : ℤ) ^ (j.val + 1 + upperCrossLo P j)
/-- Distinguished ambient Vogan packet member in Π_V(φ₁) selected by the GGP recipe. -/
def targetHi {n : ℕ} (P : CorankPair n) : PacketMember (n + 1) :=
  { chamber := fun i => decide (Even (i.val + upperCrossHi P i)) }
/-- Distinguished lower Vogan packet member in Π_V(φ₀) selected by the GGP recipe. -/
def targetLo {n : ℕ} (P : CorankPair n) : PacketMember n :=
  { chamber := fun j => decide (Even (j.val + 1 + upperCrossLo P j)) }
/-- Distinguished pair of pure inner form signatures selected by the GGP recipe. -/
def targetForms {n : ℕ} (P : CorankPair n) : RelevantForms :=
  { hiSig := memberSig (targetHi P), loSig := memberSig (targetLo P) }
private theorem neg_one_pow_eq_ite_even (k : ℕ) :
    (-1 : ℤ) ^ k = if decide (Even k) then 1 else -1 := by
  rcases Nat.even_or_odd k with hev | hodd
  · simp only [hev, decide_true, ↓reduceIte, Even.neg_one_pow]
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Odd.neg_one_pow hodd]
/-- Chamber sign vector of the distinguished ambient representation matches the upper recipe. -/
@[scoped simp] theorem sign_vec_target_hi {n : ℕ} (P : CorankPair n) (i : Fin (n + 1)) :
    signVec (targetHi P) i = ggpSignHi P i :=
  (neg_one_pow_eq_ite_even (i.val + upperCrossHi P i)).symm
/-- Chamber sign vector of the distinguished lower representation matches the lower recipe. -/
@[scoped simp] theorem sign_vec_target_lo {n : ℕ} (P : CorankPair n) (j : Fin n) :
    signVec (targetLo P) j = ggpSignLo P j :=
  (neg_one_pow_eq_ite_even (j.val + 1 + upperCrossLo P j)).symm
private def mergedSpec {n : ℕ} (P : CorankPair n) : Fin (n + 1) ⊕ Fin n → ℤ
  | Sum.inl i => spectralExp P.hiParam i
  | Sum.inr j => spectralExp P.loParam j
private def mergedRank {n : ℕ} (P : CorankPair n) (x : Fin (n + 1) ⊕ Fin n) : ℕ :=
  (Finset.univ.filter (fun y : Fin (n + 1) ⊕ Fin n => mergedSpec P x < mergedSpec P y)).card
private theorem merged_spec_injective {n : ℕ} {P : CorankPair n}
    (hHi : StrictAnti (spectralExp P.hiParam)) (hLo : StrictAnti (spectralExp P.loParam))
    (hD : IsWallFree P) : Function.Injective (mergedSpec P) := by
  intro x₁ x₂ heq
  cases x₁ with
  | inl i₁ => cases x₂ with
    | inl i₂ => exact congrArg Sum.inl (hHi.injective heq)
    | inr j₂ => exact False.elim (hD i₁ j₂ heq)
  | inr j₁ => cases x₂ with
    | inl i₂ => exact False.elim (hD i₂ j₁ heq.symm)
    | inr j₂ => exact congrArg Sum.inr (hLo.injective heq)
private theorem card_strict_anti_gt {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f) (i : Fin m) :
    (Finset.univ.filter (fun k : Fin m => f i < f k)).card = i.val := by
  have hset : Finset.univ.filter (fun k : Fin m => f i < f k) = Finset.Iio i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, hf.lt_iff_gt]
  rw [hset, Fin.card_Iio]
private theorem merged_rank_inl {n : ℕ} {P : CorankPair n}
    (hHi : StrictAnti (spectralExp P.hiParam)) (i : Fin (n + 1)) :
    mergedRank P (Sum.inl i) = i.val + upperCrossHi P i := by
  unfold mergedRank upperCrossHi
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin (n + 1),
          if mergedSpec P (Sum.inl i) < mergedSpec P (Sum.inl k) then 1 else 0) = i.val := by
    rw [← card_strict_anti_gt hHi i, Finset.card_filter]
    rfl
  rw [hleft]
  rfl
private theorem merged_rank_inr {n : ℕ} {P : CorankPair n}
    (hLo : StrictAnti (spectralExp P.loParam)) (j : Fin n) :
    mergedRank P (Sum.inr j) = j.val + upperCrossLo P j := by
  unfold mergedRank upperCrossLo
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]
  have hright : (∑ k : Fin n,
          if mergedSpec P (Sum.inr j) < mergedSpec P (Sum.inr k) then 1 else 0) = j.val := by
    rw [← card_strict_anti_gt hLo j, Finset.card_filter]
    rfl
  rw [hright, Nat.add_comm]
  rfl
private theorem strict_upper_lt_card {α : Type*} [Fintype α] (f : α → ℤ) (x : α) :
    (Finset.univ.filter (fun y : α => f x < f y)).card < Fintype.card α := by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  have hx : x ∈ Finset.univ.filter (fun y : α => f x < f y) := by
    rw [heq]
    exact Finset.mem_univ x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl] at hx
private theorem strict_upper_card_lt {α : Type*} [Fintype α]
    {f : α → ℤ} {x₁ x₂ : α} (hlt : f x₁ < f x₂) :
    (Finset.univ.filter (fun y : α => f x₂ < f y)).card <
      (Finset.univ.filter (fun y : α => f x₁ < f y)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun y hy => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact lt_trans hlt hy
  · have hx₂ : x₂ ∈ Finset.univ.filter (fun y : α => f x₁ < f y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt]
    rw [← heq] at hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl] at hx₂
private theorem strict_upper_injective {α : Type*} [Fintype α]
    {f : α → ℤ} (hf : Function.Injective f) :
    Function.Injective (fun x : α => (Finset.univ.filter (fun y : α => f x < f y)).card) := by
  intro x₁ x₂ hcard
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hf h)) with hlt | hgt
  · exact (ne_of_lt (strict_upper_card_lt hlt)) hcard.symm
  · exact (ne_of_lt (strict_upper_card_lt hgt)) hcard
private theorem sum_neg_one_pow_odd : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k = 1
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_neg_one_pow_odd m, Odd.neg_one_pow ⟨m, rfl⟩,
      Even.neg_one_pow ⟨m + 1, by omega⟩]
    ring
/-- Hermitian index difference between distinguished upper and lower members equals one. -/
theorem sig_index_target_diff {n : ℕ} {P : CorankPair n}
    (hHi : StrictAnti (spectralExp P.hiParam)) (hLo : StrictAnti (spectralExp P.loParam))
    (hD : IsWallFree P) :
    sigIndex (memberSig (targetHi P)) - sigIndex (memberSig (targetLo P)) = 1 := by
  rw [← sum_sign_vec_eq_index (targetHi P), ← sum_sign_vec_eq_index (targetLo P)]
  simp only [sign_vec_target_hi, sign_vec_target_lo, ggpSignHi, ggpSignLo]
  have hlo_neg : ∑ j : Fin n, (-1 : ℤ) ^ (j.val + 1 + upperCrossLo P j) =
        -(∑ j : Fin n, (-1 : ℤ) ^ (j.val + upperCrossLo P j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hexp : j.val + 1 + upperCrossLo P j = (j.val + upperCrossLo P j) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hlo_neg, sub_neg_eq_add]
  have hsum_merged : (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.val + upperCrossHi P i)) +
          (∑ j : Fin n, (-1 : ℤ) ^ (j.val + upperCrossLo P j)) =
        ∑ x : Fin (n + 1) ⊕ Fin n, (-1 : ℤ) ^ mergedRank P x := by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by rw [merged_rank_inl hHi i])
    · exact Finset.sum_congr rfl (fun j _ => by rw [merged_rank_inr hLo j])
  rw [hsum_merged]
  let rMap : Fin (n + 1) ⊕ Fin n → Fin (Fintype.card (Fin (n + 1) ⊕ Fin n)) :=
    fun x => ⟨mergedRank P x, strict_upper_lt_card (mergedSpec P) x⟩
  have hrInj : Function.Injective rMap := fun _ _ h =>
    strict_upper_injective (merged_spec_injective hHi hLo hD) (congrArg Fin.val h)
  have hrBij : Function.Bijective rMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hrInj, (Fintype.card_fin _).symm⟩
  let e : (Fin (n + 1) ⊕ Fin n) ≃ Fin (Fintype.card (Fin (n + 1) ⊕ Fin n)) :=
    Equiv.ofBijective rMap hrBij
  have hreindex : ∑ x : Fin (n + 1) ⊕ Fin n, (-1 : ℤ) ^ mergedRank P x =
        ∑ k : Fin (Fintype.card (Fin (n + 1) ⊕ Fin n)), (-1 : ℤ) ^ k.val := by
    rw [← Equiv.sum_comp e (fun k => (-1 : ℤ) ^ k.val)]
    rfl
  rw [hreindex, Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k)]
  have hcard : Fintype.card (Fin (n + 1) ⊕ Fin n) = 2 * n + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [hcard]
  exact sum_neg_one_pow_odd n
/-- The GGP sign recipe always selects a positive-line relevant signature pair (p₀ + 1, q₀). -/
theorem is_pos_step_target_forms {n : ℕ} {P : CorankPair n}
    (hHi : StrictAnti (spectralExp P.hiParam)) (hLo : StrictAnti (spectralExp P.loParam))
    (hD : IsWallFree P) : IsPosStep n (targetForms P) := by
  have hdiff := sig_index_target_diff hHi hLo hD
  have hsumHi := pos_add_neg_count (targetHi P)
  have hsumLo := pos_add_neg_count (targetLo P)
  unfold sigIndex memberSig at hdiff
  dsimp only at hdiff
  unfold IsPosStep targetForms memberSig IsPureSig
  dsimp only
  exact ⟨hsumLo, by omega, by omega⟩
/-- Every regular corank-one parameter pair produces both positive and dual negative steps. -/
theorem target_forms_relevant {n : ℕ} {P : CorankPair n} (hP : IsRegPair P) :
    IsRelPair n (targetForms P) ∧
      IsNegStep n
        { hiSig := memberSig (dualMember (targetHi P)),
          loSig := memberSig (dualMember (targetLo P)) } := by
  have hpos : IsPosStep n (targetForms P) := is_pos_step_target_forms
      (strict_anti_spectral hP.1) (strict_anti_spectral hP.2) (wall_free_of_reg_pair hP)
  refine ⟨(is_rel_pair_iff_pos_or_neg n _).mpr (Or.inl hpos), ?_⟩
  rw [(member_sig_pure_and_dual (targetHi P)).2, (member_sig_pure_and_dual (targetLo P)).2]
  unfold IsPosStep targetForms at hpos
  unfold IsNegStep sigSwap
  exact ⟨is_pure_sig_swap hpos.1, hpos.2.2, hpos.2.1⟩

/-! ### Spectral Projection, Multiplicity-One Sum Law, and Cauchy-Weyl Branching -/
/-- Whittaker-normalized local component character on the rank-(n + 1) Vogan packet. -/
def whittakerHi {n : ℕ} (π₁ : PacketMember (n + 1)) (i : Fin (n + 1)) : ℤ :=
  (-1 : ℤ) ^ i.val * signVec π₁ i
/-- Whittaker-normalized local component character on the rank-n Vogan packet. -/
def whittakerLo {n : ℕ} (π₀ : PacketMember n) (j : Fin n) : ℤ :=
  (-1 : ℤ) ^ (j.val + 1) * signVec π₀ j
private theorem neg_one_pow_self_mul (k : ℕ) : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num
private theorem neg_one_pow_cancel {k m : ℕ} {x : ℤ} (h : (-1 : ℤ) ^ k * x = (-1 : ℤ) ^ m) :
    x = (-1 : ℤ) ^ (k + m) := by
  calc
    x = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * x := by rw [neg_one_pow_self_mul, one_mul]
    _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * x) := by ring
    _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ m := by rw [h]
    _ = (-1 : ℤ) ^ (k + m) := (pow_add (-1 : ℤ) k m).symm
/-- Whittaker characters of the distinguished pair match alternating crossing powers. -/
theorem whittaker_target_powers {n : ℕ} (P : CorankPair n) :
    (∀ i : Fin (n + 1), whittakerHi (targetHi P) i = (-1 : ℤ) ^ upperCrossHi P i) ∧
      (∀ j : Fin n, whittakerLo (targetLo P) j = (-1 : ℤ) ^ upperCrossLo P j) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · unfold whittakerHi
    rw [sign_vec_target_hi]
    unfold ggpSignHi
    rw [pow_add, ← mul_assoc, neg_one_pow_self_mul, one_mul]
  · unfold whittakerLo
    rw [sign_vec_target_lo]
    unfold ggpSignLo
    rw [pow_add (-1 : ℤ) (j.val + 1) (upperCrossLo P j), ← mul_assoc, neg_one_pow_self_mul, one_mul]
/-- Root-number character alignment predicate matching representation signs to wall products. -/
def IsAligned {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) : Prop :=
  (∀ i : Fin (n + 1), whittakerHi π₁ i = ∏ j : Fin n, pairRootSign P i j) ∧
    (∀ j : Fin n, whittakerLo π₀ j = ∏ i : Fin (n + 1), dualWallSign P j i)
/-- Decidability of the GGP root-number alignment criterion. -/
scoped instance instDecAligned {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) : Decidable (IsAligned P π₁ π₀) :=
  inferInstanceAs (Decidable ((∀ i, whittakerHi π₁ i = ∏ j, pairRootSign P i j) ∧
    (∀ j, whittakerLo π₀ j = ∏ i, dualWallSign P j i)))
/-- Equivalence between GGP root-number alignment and equality with the unique target pair. -/
theorem is_aligned_iff_eq_target {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) :
    IsAligned P π₁ π₀ ↔ π₁ = targetHi P ∧ π₀ = targetLo P := by
  unfold IsAligned
  constructor
  · rintro ⟨h1, h0⟩
    refine ⟨sign_vec_injective (n + 1) (funext fun i => ?_),
      sign_vec_injective n (funext fun j => ?_)⟩
    · have hi := h1 i
      unfold whittakerHi at hi
      rw [(prod_root_sign_formulas P).1 i] at hi
      rw [sign_vec_target_hi]
      exact neg_one_pow_cancel hi
    · have hj := h0 j
      unfold whittakerLo at hj
      rw [(prod_root_sign_formulas P).2.1 j] at hj
      rw [sign_vec_target_lo]
      exact neg_one_pow_cancel hj
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [(prod_root_sign_formulas P).1 i, (whittaker_target_powers P).1 i]
    · rw [(prod_root_sign_formulas P).2.1 j, (whittaker_target_powers P).2 j]
/-- Local Gan-Gross-Prasad branching multiplicity across the discrete-series Vogan packet pair. -/
def branchMult {n : ℕ} (P : CorankPair n) (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) : ℕ :=
  if IsAligned P π₁ π₀ then 1 else 0
/-- Component-group character of a Vogan packet pair evaluated at endoscopic element (s₁, s₀). -/
def voganChar {n : ℕ} (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n)
    (s₁ : Fin (n + 1) → Bool) (s₀ : Fin n → Bool) : ℤ :=
  (∏ i : Fin (n + 1), if s₁ i then whittakerHi π₁ i else 1) *
    (∏ j : Fin n, if s₀ j then whittakerLo π₀ j else 1)
/-- Endoscopic trace-formula root-number transfer character on the component group. -/
def transferChar {n : ℕ} (P : CorankPair n) (s₁ : Fin (n + 1) → Bool) (s₀ : Fin n → Bool) : ℤ :=
  (∏ i : Fin (n + 1), if s₁ i then (∏ j : Fin n, pairRootSign P i j) else 1) *
    (∏ j : Fin n, if s₀ j then (∏ i : Fin (n + 1), dualWallSign P j i) else 1)
/-- Unnormalized Beuzart-Plessis component-group spectral inner product in Z. -/
def spectralSum {n : ℕ} (P : CorankPair n) (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) : ℤ :=
  ∑ s₁ : Fin (n + 1) → Bool, ∑ s₀ : Fin n → Bool, voganChar π₁ π₀ s₁ s₀ * transferChar P s₁ s₀
/-- Complexified Beuzart-Plessis trace-formula spectral projection sum on the component group. -/
def complexTrace {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) : ℂ :=
  ∑ s₁ : Fin (n + 1) → Bool,
    ∑ s₀ : Fin n → Bool, (voganChar π₁ π₀ s₁ s₀ : ℂ) * (transferChar P s₁ s₀ : ℂ)
private theorem sum_bool_char_prod {m : ℕ} (a b : Fin m → ℤ)
    (ha : IsSignVec m a) (hb : IsSignVec m b) :
    (∑ s : Fin m → Bool,
        (∏ i : Fin m, if s i then a i else 1) * (∏ i : Fin m, if s i then b i else 1)) =
      if a = b then (2 : ℤ) ^ m else 0 := by
  trans ∑ s : Fin m → Bool, ∏ i : Fin m, if s i then a i * b i else 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases s i
    · simp
    · simp
  trans ∏ i : Fin m, ∑ x : Bool, (if x then a i * b i else (1 : ℤ))
  · simpa only [Finset.univ_eq_attach] using
      (Fintype.prod_sum (fun (i : Fin m) (x : Bool) => if x then a i * b i else (1 : ℤ))).symm
  trans ∏ i : Fin m, (a i * b i + 1)
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp
  split_ifs with heq
  · subst heq
    trans ∏ _i : Fin m, (2 : ℤ)
    · apply Finset.prod_congr rfl
      intro i _
      rcases ha i with h1 | hm1
      · rw [h1]
        ring
      · rw [hm1]
        ring
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hex : ∃ i : Fin m, a i ≠ b i := by
      by_contra hall
      exact heq (funext fun i => Decidable.byContradiction fun hne => hall ⟨i, hne⟩)
    rcases hex with ⟨i₀, hi₀⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    rcases ha i₀ with ha1 | ham1
    · rcases hb i₀ with hb1 | hbm1
      · exact False.elim (hi₀ (ha1.trans hb1.symm))
      · rw [ha1, hbm1]
        ring
    · rcases hb i₀ with hb1 | hbm1
      · rw [ham1, hb1]
        ring
      · exact False.elim (hi₀ (ham1.trans hbm1.symm))
private theorem is_sign_pow {m : ℕ} (f : Fin m → ℕ) : IsSignVec m (fun i => (-1 : ℤ) ^ f i) :=
  fun i => (Nat.even_or_odd (f i)).imp Even.neg_one_pow Odd.neg_one_pow
private theorem is_sign_pow_mul {m : ℕ} (f : Fin m → ℕ) (π : PacketMember m) :
    IsSignVec m (fun i => (-1 : ℤ) ^ f i * signVec π i) := by
  intro i
  have hp : (-1 : ℤ) ^ f i = 1 ∨ (-1 : ℤ) ^ f i = -1 := is_sign_pow f i
  rcases hp with hp1 | hpm1
  · simpa only [hp1, one_mul] using (is_sign_vec_and_sq π i).1 i
  · rcases (is_sign_vec_and_sq π i).1 i with hs | hs
    · simp [hpm1, hs]
    · simp [hpm1, hs]
private theorem is_sign_whittaker_hi {n : ℕ} (π₁ : PacketMember (n + 1)) :
    IsSignVec (n + 1) (whittakerHi π₁) := is_sign_pow_mul Fin.val π₁
private theorem is_sign_whittaker_lo {n : ℕ} (π₀ : PacketMember n) :
    IsSignVec n (whittakerLo π₀) := is_sign_pow_mul (fun j => j.val + 1) π₀
private theorem is_sign_root_hi {n : ℕ} (P : CorankPair n) :
    IsSignVec (n + 1) (fun i => ∏ j : Fin n, pairRootSign P i j) := by
  simpa only [(prod_root_sign_formulas P).1] using is_sign_pow (upperCrossHi P)
private theorem is_sign_root_lo {n : ℕ} (P : CorankPair n) :
    IsSignVec n (fun j => ∏ i : Fin (n + 1), dualWallSign P j i) := by
  simpa only [(prod_root_sign_formulas P).2.1] using is_sign_pow (upperCrossLo P)
/-- Equivalence of He chamber sign multiplicity and Beuzart-Plessis trace spectral projection. -/
theorem spectral_sum_eq_branch_mult {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) :
    spectralSum P π₁ π₀ = (2 : ℤ) ^ (2 * n + 1) * (branchMult P π₁ π₀ : ℤ) ∧
      complexTrace P π₁ π₀ = (2 : ℂ) ^ (2 * n + 1) * (branchMult P π₁ π₀ : ℂ) := by
  have hZ : spectralSum P π₁ π₀ = (2 : ℤ) ^ (2 * n + 1) * (branchMult P π₁ π₀ : ℤ) := by
    unfold spectralSum voganChar transferChar branchMult
    trans (∑ s₁ : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), if s₁ i then whittakerHi π₁ i else 1) *
          (∏ i : Fin (n + 1), if s₁ i then (∏ j : Fin n, pairRootSign P i j) else 1)) *
      (∑ s₀ : Fin n → Bool, (∏ j : Fin n, if s₀ j then whittakerLo π₀ j else 1) *
          (∏ j : Fin n, if s₀ j then (∏ i : Fin (n + 1), dualWallSign P j i) else 1))
    · rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₀ _ => by ring))
    rw [sum_bool_char_prod _ _ (is_sign_whittaker_hi π₁) (is_sign_root_hi P)]
    rw [sum_bool_char_prod _ _ (is_sign_whittaker_lo π₀) (is_sign_root_lo P)]
    have hiff : (whittakerHi π₁ = (fun i => ∏ j : Fin n, pairRootSign P i j) ∧
            whittakerLo π₀ = (fun j => ∏ i : Fin (n + 1), dualWallSign P j i)) ↔
          IsAligned P π₁ π₀ := by
      unfold IsAligned
      rw [funext_iff, funext_iff]
    by_cases hA : IsAligned P π₁ π₀
    · rcases hiff.mpr hA with ⟨h1, h0⟩
      rw [ite_true_of h1, ite_true_of h0, ite_true_of hA]
      have hexp : (n + 1) + n = 2 * n + 1 := by omega
      rw [← pow_add, hexp, Nat.cast_one, mul_one]
    · rw [ite_false_of hA, Nat.cast_zero, mul_zero]
      by_cases h1 : whittakerHi π₁ = fun i => ∏ j : Fin n, pairRootSign P i j
      · have h0 : whittakerLo π₀ ≠ fun j => ∏ i : Fin (n + 1), dualWallSign P j i :=
          fun hc => hA (hiff.mp ⟨h1, hc⟩)
        rw [ite_true_of h1, ite_false_of h0, mul_zero]
      · rw [ite_false_of h1, zero_mul]
  refine ⟨hZ, ?_⟩
  unfold spectralSum at hZ
  unfold complexTrace
  exact_mod_cast hZ
/-- Orthogonality of Vogan component-group characters across packet representation pairs. -/
theorem sum_vogan_char_ortho {n : ℕ} (π₁ π₁' : PacketMember (n + 1)) (π₀ π₀' : PacketMember n) :
    (∑ s₁ : Fin (n + 1) → Bool,
      ∑ s₀ : Fin n → Bool, voganChar π₁ π₀ s₁ s₀ * voganChar π₁' π₀' s₁ s₀) =
      if π₁ = π₁' ∧ π₀ = π₀' then (2 : ℤ) ^ (2 * n + 1) else 0 := by
  unfold voganChar
  trans (∑ s₁ : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), if s₁ i then whittakerHi π₁ i else 1) *
        (∏ i : Fin (n + 1), if s₁ i then whittakerHi π₁' i else 1)) *
    (∑ s₀ : Fin n → Bool, (∏ j : Fin n, if s₀ j then whittakerLo π₀ j else 1) *
        (∏ j : Fin n, if s₀ j then whittakerLo π₀' j else 1))
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₀ _ => by ring))
  rw [sum_bool_char_prod _ _ (is_sign_whittaker_hi π₁) (is_sign_whittaker_hi π₁')]
  rw [sum_bool_char_prod _ _ (is_sign_whittaker_lo π₀) (is_sign_whittaker_lo π₀')]
  have h1iff : whittakerHi π₁ = whittakerHi π₁' ↔ π₁ = π₁' := by
    refine ⟨fun h => sign_vec_injective (n + 1) (funext fun i => ?_), fun h => h ▸ rfl⟩
    have hi := congrArg (fun f => f i) h
    unfold whittakerHi at hi
    exact mul_left_cancel₀ (pow_ne_zero _ (by omega)) hi
  have h0iff : whittakerLo π₀ = whittakerLo π₀' ↔ π₀ = π₀' := by
    refine ⟨fun h => sign_vec_injective n (funext fun j => ?_), fun h => h ▸ rfl⟩
    have hj := congrArg (fun f => f j) h
    unfold whittakerLo at hj
    exact mul_left_cancel₀ (pow_ne_zero _ (by omega)) hj
  by_cases heq1 : π₁ = π₁'
  · by_cases heq0 : π₀ = π₀'
    · rw [ite_true_of (h1iff.mpr heq1), ite_true_of (h0iff.mpr heq0), ite_true_of ⟨heq1, heq0⟩]
      have hexp : (n + 1) + n = 2 * n + 1 := by omega
      rw [← pow_add, hexp]
    · have hne0 : whittakerLo π₀ ≠ whittakerLo π₀' := fun hc => heq0 (h0iff.mp hc)
      have hnot : ¬(π₁ = π₁' ∧ π₀ = π₀') := fun h => heq0 h.2
      rw [ite_true_of (h1iff.mpr heq1), ite_false_of hne0, ite_false_of hnot, mul_zero]
  · have hne1 : whittakerHi π₁ ≠ whittakerHi π₁' := fun hc => heq1 (h1iff.mp hc)
    have hnot : ¬(π₁ = π₁' ∧ π₀ = π₀') := fun h => heq1 h.1
    rw [ite_false_of hne1, ite_false_of hnot, zero_mul]
/-- Fourier uniqueness of packet multiplicity from endoscopic character transfer identities. -/
theorem eq_branch_mult_of_transfer {n : ℕ} (P : CorankPair n)
    (mult : PacketMember (n + 1) → PacketMember n → ℤ)
    (htransfer : ∀ (s₁ : Fin (n + 1) → Bool) (s₀ : Fin n → Bool),
      (∑ π : PacketMember (n + 1) × PacketMember n,
        mult π.1 π.2 * voganChar π.1 π.2 s₁ s₀) = transferChar P s₁ s₀)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) :
    mult π₁ π₀ = (branchMult P π₁ π₀ : ℤ) := by
  have hinner : spectralSum P π₁ π₀ = (2 : ℤ) ^ (2 * n + 1) * mult π₁ π₀ := by
    unfold spectralSum
    trans ∑ s₁ : Fin (n + 1) → Bool, ∑ s₀ : Fin n → Bool,
        ∑ π : PacketMember (n + 1) × PacketMember n,
          mult π.1 π.2 * (voganChar π₁ π₀ s₁ s₀ * voganChar π.1 π.2 s₁ s₀)
    · apply Finset.sum_congr rfl
      intro s₁ _
      apply Finset.sum_congr rfl
      intro s₀ _
      rw [← htransfer s₁ s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    trans ∑ s₁ : Fin (n + 1) → Bool, ∑ π : PacketMember (n + 1) × PacketMember n,
        ∑ s₀ : Fin n → Bool, mult π.1 π.2 * (voganChar π₁ π₀ s₁ s₀ * voganChar π.1 π.2 s₁ s₀)
    · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    trans ∑ π : PacketMember (n + 1) × PacketMember n,
        mult π.1 π.2 * (∑ s₁ : Fin (n + 1) → Bool, ∑ s₀ : Fin n → Bool,
          voganChar π₁ π₀ s₁ s₀ * voganChar π.1 π.2 s₁ s₀)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro π _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    trans ∑ π : PacketMember (n + 1) × PacketMember n,
        if π = (π₁, π₀) then (2 : ℤ) ^ (2 * n + 1) * mult π.1 π.2 else 0
    · apply Finset.sum_congr rfl
      intro π _
      rw [sum_vogan_char_ortho π₁ π.1 π₀ π.2]
      have heq_iff : (π₁ = π.1 ∧ π₀ = π.2) ↔ π = (π₁, π₀) := by
        cases π
        simp only [Prod.mk.injEq, eq_comm]
      by_cases hp : π = (π₁, π₀)
      · rw [ite_true_of (heq_iff.mpr hp), ite_true_of hp, mul_comm]
      · have hnp : ¬(π₁ = π.1 ∧ π₀ = π.2) := fun hc => hp (heq_iff.mp hc)
        rw [ite_false_of hnp, ite_false_of hp, mul_zero]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [(spectral_sum_eq_branch_mult P π₁ π₀).1] at hinner
  exact (mul_left_cancel₀ (pow_ne_zero _ (by omega)) hinner).symm
/-- Archimedean multiplicity-one bound and exact characterization on Vogan packet pairs. -/
theorem branch_mult_le_and_eq_one {n : ℕ} (P : CorankPair n)
    (π₁ : PacketMember (n + 1)) (π₀ : PacketMember n) :
    branchMult P π₁ π₀ ≤ 1 ∧ (branchMult P π₁ π₀ = 1 ↔ π₁ = targetHi P ∧ π₀ = targetLo P) := by
  unfold branchMult
  rw [← is_aligned_iff_eq_target]
  by_cases h : IsAligned P π₁ π₀
  · simp [h]
  · simp [h]
/-- Exact Gan-Gross-Prasad Vogan packet sum identity and iterated sum law. -/
theorem sum_branch_mult_packet {n : ℕ} (P : CorankPair n) :
    (∑ π : PacketMember (n + 1) × PacketMember n, branchMult P π.1 π.2) = 1 ∧
      (∑ π₁ : PacketMember (n + 1), ∑ π₀ : PacketMember n, branchMult P π₁ π₀) = 1 := by
  have hprod : (∑ π : PacketMember (n + 1) × PacketMember n, branchMult P π.1 π.2) = 1 := by
    trans ∑ π : PacketMember (n + 1) × PacketMember n,
        if π = (targetHi P, targetLo P) then 1 else 0
    · apply Finset.sum_congr rfl
      intro π _
      unfold branchMult
      by_cases h : IsAligned P π.1 π.2
      · have hp : π = (targetHi P, targetLo P) := by
          cases π
          simpa only [Prod.mk.injEq] using (is_aligned_iff_eq_target P _ _).mp h
        rw [ite_true_of h, ite_true_of hp]
      · have hnp : π ≠ (targetHi P, targetLo P) := by
          intro hp
          cases π
          simp only [Prod.mk.injEq] at hp
          exact h ((is_aligned_iff_eq_target P _ _).mpr hp)
        rw [ite_false_of h, ite_false_of hnp]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨hprod, ?_⟩
  rw [← Fintype.sum_prod_type' (fun π₁ π₀ => branchMult P π₁ π₀)]
  exact hprod
/-- Existence and uniqueness of the distinguished Vogan packet representation pair. -/
theorem exists_unique_distinguished {n : ℕ} (P : CorankPair n) :
    ∃! π : PacketMember (n + 1) × PacketMember n, branchMult P π.1 π.2 = 1 := by
  refine ⟨(targetHi P, targetLo P), ?_, ?_⟩
  · exact (branch_mult_le_and_eq_one P (targetHi P) (targetLo P)).2.mpr ⟨rfl, rfl⟩
  · rintro ⟨π₁, π₀⟩ h1
    rcases (branch_mult_le_and_eq_one P π₁ π₀).2.mp h1 with ⟨rfl, rfl⟩
    rfl
/-- Classical Cauchy interlacing predicate λ₀ > μ₀ > λ₁ > ... > μ_{n-1} > λ_n. -/
def IsCauchy {n : ℕ} (P : CorankPair n) : Prop :=
  (∀ j : Fin n, spectralExp P.loParam j < spectralExp P.hiParam j.castSucc) ∧
    (∀ j : Fin n, spectralExp P.hiParam j.succ < spectralExp P.loParam j)
private theorem cauchy_hi_lt_aux {n : ℕ} {P : CorankPair n} (hC : IsCauchy P) :
    ∀ (b : ℕ) (hb : b < n + 1) (a : Fin (n + 1)),
      a.val < b → spectralExp P.hiParam ⟨b, hb⟩ < spectralExp P.hiParam a
  | 0, _, _, hab => False.elim (Nat.not_lt_zero _ hab)
  | k + 1, hb, a, hab => by
    have hk : k < n := Nat.lt_of_succ_lt_succ hb
    let j : Fin n := ⟨k, hk⟩
    have hstep : spectralExp P.hiParam ⟨k + 1, hb⟩ <
          spectralExp P.hiParam ⟨k, Nat.lt_succ_of_lt hk⟩ := lt_trans (hC.2 j) (hC.1 j)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with heq | hlt
    · have ha : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = a := Fin.ext heq.symm
      exact ha ▸ hstep
    · exact lt_trans hstep (cauchy_hi_lt_aux hC k (Nat.lt_succ_of_lt hk) a hlt)
/-- Under Cauchy interlacing, the upper crossing counts are i and j + 1 respectively. -/
theorem upper_cross_of_cauchy {n : ℕ} {P : CorankPair n} (hC : IsCauchy P) :
    (∀ i : Fin (n + 1), upperCrossHi P i = i.val) ∧
      (∀ j : Fin n, upperCrossLo P j = j.val + 1) := by
  have hAntiHi : StrictAnti (spectralExp P.hiParam) := fun a b hab =>
    cauchy_hi_lt_aux hC b.val b.isLt a hab
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hset :
        Finset.univ.filter (fun j : Fin n => spectralExp P.hiParam i < spectralExp P.loParam j) =
          Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hlt => ?_, fun hjlt => ?_⟩
      · by_contra hge
        have hle : i ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Nat.not_lt.mp hge)
        exact not_lt_of_ge (hAntiHi.antitone hle) (lt_trans hlt (hC.1 j))
      · have hsucc_le : j.succ ≤ i := Fin.le_iff_val_le_val.mpr hjlt
        exact lt_of_le_of_lt (hAntiHi.antitone hsucc_le) (hC.2 j)
    unfold upperCrossHi
    rw [hset]
    have hbi :
        (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = (Finset.Iio i).card := by
      apply Finset.card_bij (fun (j : Fin n) _ => j.castSucc)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa only [Finset.mem_Iio, Fin.lt_def, Fin.val_castSucc] using hj
      · exact fun _ _ _ _ heq => Fin.castSucc_inj.mp heq
      · intro k hk
        simp only [Finset.mem_Iio] at hk
        have hklt : k.val < n := lt_of_lt_of_le hk (Nat.le_of_lt_succ i.isLt)
        refine ⟨⟨k.val, hklt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    rw [hbi, Fin.card_Iio]
  · have hset : Finset.univ.filter (fun i : Fin (n + 1) =>
            spectralExp P.loParam j < spectralExp P.hiParam i) = Finset.Iio j.succ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      refine ⟨fun hlt => ?_, fun hilt => ?_⟩
      · by_contra hge
        have hle : j.succ ≤ i := Nat.not_lt.mp hge
        exact not_lt_of_ge (hAntiHi.antitone hle) (lt_trans (hC.2 j) hlt)
      · have hle : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hilt
        exact lt_of_lt_of_le (hC.1 j) (hAntiHi.antitone hle)
    unfold upperCrossLo
    rw [hset, Fin.card_Iio, Fin.val_succ]
/-- Classical Weyl branching theorem: Cauchy interlacing forces compact signatures (n+1,0)×(n,0). -/
theorem cauchy_compact_branching {n : ℕ} {P : CorankPair n} (hC : IsCauchy P) :
    memberSig (targetHi P) = { pos := n + 1, neg := 0 } ∧
      memberSig (targetLo P) = { pos := n, neg := 0 } := by
  have hhi_true : ∀ i : Fin (n + 1), (targetHi P).chamber i = true := by
    intro i
    dsimp only [targetHi]
    rw [(upper_cross_of_cauchy hC).1 i]
    simp only [decide_eq_true_eq]
    exact ⟨i.val, rfl⟩
  have hlo_true : ∀ j : Fin n, (targetLo P).chamber j = true := by
    intro j
    dsimp only [targetLo]
    rw [(upper_cross_of_cauchy hC).2 j]
    simp only [decide_eq_true_eq]
    exact ⟨j.val + 1, by omega⟩
  constructor
  · apply eq_of_pure_sig_eq_pos (member_sig_pure_and_dual (targetHi P)).1 (by simp [IsPureSig])
    unfold memberSig posCount
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => (targetHi P).chamber i = true) =
          Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, hhi_true i, and_self]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · apply eq_of_pure_sig_eq_pos (member_sig_pure_and_dual (targetLo P)).1 (by simp [IsPureSig])
    unfold memberSig posCount
    have hfilt :
        Finset.univ.filter (fun j : Fin n => (targetLo P).chamber j = true) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, hlo_true j, and_self]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-! ### Concrete Ground Packet Pairs and Non-Compact Wall Crossings in Ranks (3, 2) and (4, 3) -/
/-- Cauchy-interlaced corank-one Harish-Chandra parameter pair of ranks three and two. -/
def cauchyTwo : CorankPair 2 :=
  { hiParam := { weight := ![2, 0, -2], shift := 0 },
    loParam := { weight := ![1, -1], shift := 1 } }
/-- Single-wall-crossed non-compact parameter pair of ranks three and two. -/
def lorentzTwo : CorankPair 2 :=
  { hiParam := { weight := ![2, 0, -2], shift := 0 },
    loParam := { weight := ![3, -1], shift := 1 } }
/-- Double-wall-crossed signature-(1,2)×(0,2) parameter pair of ranks three and two. -/
def deepTwo : CorankPair 2 :=
  { hiParam := { weight := ![2, 0, -2], shift := 0 },
    loParam := { weight := ![4, 1], shift := 1 } }
/-- Cauchy-interlaced corank-one Harish-Chandra parameter pair of ranks four and three. -/
def cauchyThree : CorankPair 3 :=
  { hiParam := { weight := ![3, 1, -1, -3], shift := 1 },
    loParam := { weight := ![2, 0, -2], shift := 0 } }
/-- Split-signature U(2,2)×U(1,2) wall-crossed parameter pair of ranks four and three. -/
def splitThree : CorankPair 3 :=
  { hiParam := { weight := ![3, 1, -1, -3], shift := 1 },
    loParam := { weight := ![5, 2, -2], shift := 0 } }
/-- Ground check of fields, regularity, and lower weight on concrete corank-one pairs. -/
theorem corank_pair_grounds : cauchyTwo.hiParam.shift = 0 ∧ cauchyTwo.loParam.weight 0 = 1 ∧
      IsRegPair cauchyTwo ∧ IsRegPair splitThree :=
  ⟨rfl, rfl, ⟨⟨by omega, by decide, by decide⟩, ⟨by omega, by decide, by decide⟩⟩,
    ⟨⟨by omega, by decide, by decide⟩, ⟨by omega, by decide, by decide⟩⟩⟩
/-- Ground verification of wall-freeness and Cauchy interlacing on concrete pairs. -/
theorem cauchy_and_wall_grounds : IsWallFree lorentzTwo ∧ IsWallFree splitThree ∧
      IsCauchy cauchyTwo ∧ IsCauchy cauchyThree := by
  unfold IsWallFree
  exact ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
/-- Ground verification of root-number alignment and non-Cauchy crossing on concrete pairs. -/
theorem aligned_and_mult_grounds : IsAligned cauchyTwo (targetHi cauchyTwo) (targetLo cauchyTwo) ∧
      IsAligned splitThree (targetHi splitThree) (targetLo splitThree) ∧
      branchMult splitThree (targetHi splitThree) (targetLo splitThree) = 1 ∧
      ¬IsCauchy splitThree :=
  ⟨(is_aligned_iff_eq_target _ _ _).mpr ⟨rfl, rfl⟩,
    (is_aligned_iff_eq_target _ _ _).mpr ⟨rfl, rfl⟩,
    (branch_mult_le_and_eq_one _ _ _).2.mpr ⟨rfl, rfl⟩,
    fun hC => absurd (hC.1 0) (by decide)⟩
/-- Complete rank-(3, 2) wall-crossing transition across all three relevant pure inner forms. -/
theorem rank_three_two_shifts :
    targetForms cauchyTwo = compactForms ∧ targetForms lorentzTwo = lorentzForms ∧
      targetForms deepTwo = { hiSig := { pos := 1, neg := 2 }, loSig := { pos := 0, neg := 2 } } :=
  ⟨by decide, by decide, by decide⟩
/-- Rank-(4, 3) wall-crossing shift from compact U(4,0)×U(3,0) to split U(2,2)×U(1,2). -/
theorem rank_four_three_shifts :
    targetForms cauchyThree = { hiSig := { pos := 4, neg := 0 }, loSig := { pos := 3, neg := 0 } } ∧
      targetForms splitThree = { hiSig := splitSigFour, loSig := { pos := 1, neg := 2 } } ∧
      inversionCnt splitThree = 8 ∧ deepNegForms.hiSig.neg = 3 :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- Ground evaluation of the endoscopic root-number transfer character on cauchyTwo. -/
theorem transfer_char_ground :
    transferChar cauchyTwo (fun _ => false) (fun _ => false) = 1 := by decide

end RepresentationTheory.RealReductive.DiscretePacketBranch
