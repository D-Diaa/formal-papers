module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed Arthur–Langlands Truncation and Asymptotic Exponential-Polynomial Isolation
Chaudouard–Zydor mixed Arthur–Langlands truncation $\Lambda^T$ and exponential-polynomial
regularization for $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ and $U(V_{n+1}) \times U(V_n)$:
1. Parabolic posets (`card_parabolic_le_rank`), acute/obtuse Weyl and coweight cones, Möbius
   inversion, and Langlands cone inversion.
2. `𝕜`-linear $\Lambda^T$, cuspidal invariance, Arthur factorization, acute-cone vanishing,
   idempotence $\Lambda^T \circ \Lambda^T = \Lambda^T$, Witt involutions, and Siegel `HasSum`.
3. `[Field K] [CharZero K]` shift rigidity, exponential-polynomial rays, constant-term isolation,
   automatic degree-`0` reduction, spectral-gap decay, and endoscopic matching $I(f') = J(f)$.
4. Rank-`1`/`2` closed formulas, ground witnesses, and sharpness of truncation hypotheses.
References: P.-H. Chaudouard and M. Zydor (2021), Duke Math. J. 170, 2219–2291, Thm. 1.3;
R. Beuzart-Plessis, P.-H. Chaudouard, and M. Zydor (2022), Publ. Math. IHÉS 135, 183–336, §3–§6;
J. Arthur (1978, 1980), Duke Math. J. 45, 911–952, and Compos. Math. 40, 87–121.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumberTheory.Automorphic.ArthurTruncateRtf

/-! ### 1. Parabolic Subset Posets, Acute/Obtuse Weyl Cones, and Langlands Inversion -/

private theorem sdiff_disjoint_and_union {α : Type*} [DecidableEq α] {R S Q : Finset α}
    (hRS : R ⊆ S) (hSQ : S ⊆ Q) : Disjoint (Q \ S) (S \ R) ∧ (Q \ S) ∪ (S \ R) = Q \ R := by
  refine ⟨Finset.disjoint_left.mpr (fun _ hxQS hxSR =>
    (Finset.mem_sdiff.mp hxQS).2 (Finset.mem_sdiff.mp hxSR).1), ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  refine ⟨?_, fun ⟨hxQ, hxR⟩ => if hxS : x ∈ S then Or.inr ⟨hxS, hxR⟩ else Or.inl ⟨hxQ, hxS⟩⟩
  rintro (⟨hxQ, hxS⟩ | ⟨hxS, hxR⟩)
  · exact ⟨hxQ, fun hxR => hxS (hRS hxR)⟩
  · exact ⟨hSQ hxS, hxR⟩
private theorem sdiff_union_eq_sdiff_sdiff {n : ℕ} (R Q U : Finset (Fin n)) :
    Q \ (R ∪ U) = (Q \ R) \ U := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto
/-- Every parabolic subset `S : Finset (Fin n)` has cardinality at most the ambient rank `n`. -/
theorem card_parabolic_le_rank (n : ℕ) (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using Finset.card_le_univ S
/-- Parabolic coroot corank `|Finset.univ \ S|` of a standard parabolic subset `S ⊆ Fin n`. -/
def parabolicCorank (n : ℕ) (S : Finset (Fin n)) : ℕ := (Finset.univ \ S).card
/-- Guarded subtraction identity `parabolicCorank n S = n - S.card`. -/
theorem parabolicCorank_eq_sub (n : ℕ) (S : Finset (Fin n)) : parabolicCorank n S = n - S.card := by
  unfold parabolicCorank
  rw [Finset.card_sdiff]
  simp
/-- The parabolic corank of the minimal parabolic `∅` equals the ambient rank `n`. -/
@[scoped simp] theorem parabolicCorank_empty (n : ℕ) :
    parabolicCorank n (∅ : Finset (Fin n)) = n := by simp [parabolicCorank]
/-- The parabolic corank of the ambient parabolic `Finset.univ` is `0`. -/
@[scoped simp] theorem parabolicCorank_univ (n : ℕ) :
    parabolicCorank n (Finset.univ : Finset (Fin n)) = 0 := by simp [parabolicCorank]
/-- Additive recovery `parabolicCorank n S + S.card = n` for every `S : Finset (Fin n)`. -/
theorem parabolicCorank_add_card (n : ℕ) (S : Finset (Fin n)) :
    parabolicCorank n S + S.card = n := by
  rw [parabolicCorank_eq_sub]
  exact Nat.sub_add_cancel (card_parabolic_le_rank n S)
/-- Alternating Arthur sign `(-1)^(n - |S|)` attached to a standard parabolic `S ⊆ Fin n`. -/
def arthurSign (n : ℕ) (S : Finset (Fin n)) : ℤ := (-1 : ℤ) ^ parabolicCorank n S
/-- Relative Arthur sign `(-1)^(|Q \ S|)` for nested parabolic subsets `S, Q ⊆ Fin n`. -/
def relArthurSign {n : ℕ} (S Q : Finset (Fin n)) : ℤ := (-1 : ℤ) ^ (Q \ S).card
/-- At the ambient group `Finset.univ`, the Arthur sign is `1`. -/
@[scoped simp] theorem arthurSign_univ (n : ℕ) :
    arthurSign n (Finset.univ : Finset (Fin n)) = 1 := by simp [arthurSign]
/-- At the minimal parabolic `∅`, the Arthur sign is `(-1)^n`. -/
@[scoped simp] theorem arthurSign_empty (n : ℕ) :
    arthurSign n (∅ : Finset (Fin n)) = (-1 : ℤ) ^ n := by simp [arthurSign]
/-- On the diagonal `S = Q`, the relative Arthur sign equals `1`. -/
@[scoped simp] theorem relArthurSign_self {n : ℕ} (Q : Finset (Fin n)) :
    relArthurSign Q Q = 1 := by simp [relArthurSign]
/-- Relative Arthur sign against `Finset.univ` agrees with `arthurSign n S`. -/
theorem relArthurSign_univ {n : ℕ} (S : Finset (Fin n)) :
    relArthurSign S Finset.univ = arthurSign n S := rfl
/-- Multiplicativity of relative Arthur signs along a parabolic chain `R ⊆ S ⊆ Q`. -/
theorem relArthurSign_mul {n : ℕ} {R S Q : Finset (Fin n)} (hRS : R ⊆ S) (hSQ : S ⊆ Q) :
    relArthurSign S Q * relArthurSign R S = relArthurSign R Q := by
  unfold relArthurSign
  rcases sdiff_disjoint_and_union hRS hSQ with ⟨hdisj, hunion⟩
  rw [← pow_add, ← Finset.card_union_of_disjoint hdisj, hunion]
/-- Product-form indicator of the relative acute Weyl cone `∀ i ∈ Q \ S, T i < H i`. -/
noncomputable def relAcuteCone {n : ℕ} (S Q : Finset (Fin n)) (T H : Fin n → ℝ) : ℝ :=
  ∏ i ∈ Q \ S, if T i < H i then (1 : ℝ) else 0
/-- Indicator of the ambient acute Weyl cone `∀ i ∉ S, T i < H i`. -/
noncomputable def acuteCone {n : ℕ} (S : Finset (Fin n)) (T H : Fin n → ℝ) : ℝ :=
  relAcuteCone S Finset.univ T H
/-- Complementary obtuse Levi-chamber indicator `∀ i ∈ Q \ S, H i ≤ T i`. -/
noncomputable def relObtuseCone {n : ℕ} (S Q : Finset (Fin n)) (T H : Fin n → ℝ) : ℝ :=
  ∏ i ∈ Q \ S, if H i ≤ T i then (1 : ℝ) else 0
/-- Ambient obtuse Levi-chamber indicator `∀ i ∉ S, H i ≤ T i`. -/
noncomputable def obtuseCone {n : ℕ} (S : Finset (Fin n)) (T H : Fin n → ℝ) : ℝ :=
  relObtuseCone S Finset.univ T H
/-- Geometric acute coweight cone in an abstract real inner-product space `E`. -/
noncomputable def coweightCone {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ϖ : Fin n → E) (S : Finset (Fin n)) (T H : E) : ℝ :=
  ∏ i ∈ Finset.univ \ S, if 0 < inner ℝ (ϖ i) (H - T) then (1 : ℝ) else 0
/-- At `S = Q`, the relative acute cone indicator is identically `1`. -/
@[scoped simp] theorem relAcuteCone_self {n : ℕ} (Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    relAcuteCone Q Q T H = 1 := by simp [relAcuteCone]
/-- At `Finset.univ`, the ambient acute cone indicator is identically `1`. -/
@[scoped simp] theorem acuteCone_univ {n : ℕ} (T H : Fin n → ℝ) :
    acuteCone (Finset.univ : Finset (Fin n)) T H = 1 := by simp [acuteCone]
/-- At `S = Q`, the relative obtuse cone indicator is identically `1`. -/
@[scoped simp] theorem relObtuseCone_self {n : ℕ} (Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    relObtuseCone Q Q T H = 1 := by simp [relObtuseCone]
/-- At `Finset.univ`, the ambient obtuse cone indicator is identically `1`. -/
@[scoped simp] theorem obtuseCone_univ {n : ℕ} (T H : Fin n → ℝ) :
    obtuseCone (Finset.univ : Finset (Fin n)) T H = 1 := by simp [obtuseCone]
/-- Exact characterization of `relAcuteCone S Q T H = 1` versus `0` by wall inequalities. -/
theorem relAcuteCone_eq_ite {n : ℕ} (S Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    relAcuteCone S Q T H =
      by classical exact if ∀ i ∈ Q \ S, T i < H i then (1 : ℝ) else 0 := by
  classical
  unfold relAcuteCone
  split_ifs with hall
  · exact Finset.prod_eq_one (fun i hi => by simp [hall i hi])
  · rcases Classical.not_forall.mp hall with ⟨i₀, hi₀⟩
    rw [not_imp] at hi₀
    exact Finset.prod_eq_zero hi₀.1 (by simp [hi₀.2])
/-- Exact characterization of `relObtuseCone S Q T H = 1` versus `0` by wall inequalities. -/
theorem relObtuseCone_eq_ite {n : ℕ} (S Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    relObtuseCone S Q T H =
      by classical exact if ∀ i ∈ Q \ S, H i ≤ T i then (1 : ℝ) else 0 := by
  classical
  unfold relObtuseCone
  split_ifs with hall
  · exact Finset.prod_eq_one (fun i hi => by simp [hall i hi])
  · rcases Classical.not_forall.mp hall with ⟨i₀, hi₀⟩
    rw [not_imp] at hi₀
    exact Finset.prod_eq_zero hi₀.1 (by simp [hi₀.2])
/-- On `EuclideanSpace ℝ (Fin n)` with standard basis coweights, `coweightCone` is `acuteCone`. -/
theorem coweightCone_euclidean_basis {n : ℕ} (S : Finset (Fin n)) (T H : EuclideanSpace ℝ (Fin n)) :
    coweightCone (fun i => EuclideanSpace.single i (1 : ℝ)) S T H =
      acuteCone S (fun i => T i) (fun i => H i) := by
  unfold coweightCone acuteCone relAcuteCone
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hip : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (H - T) = H i - T i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [hne]
    · exact fun hnot => False.elim (hnot (Finset.mem_univ i))
  simp only [hip, sub_pos]
/-- Multiplicativity of relative acute cones along a chain `R ⊆ S ⊆ Q`. -/
theorem relAcuteCone_mul {n : ℕ} {R S Q : Finset (Fin n)} (hRS : R ⊆ S) (hSQ : S ⊆ Q)
    (T H : Fin n → ℝ) : relAcuteCone S Q T H * relAcuteCone R S T H = relAcuteCone R Q T H := by
  unfold relAcuteCone
  rcases sdiff_disjoint_and_union hRS hSQ with ⟨hdisj, hunion⟩
  rw [← Finset.prod_union hdisj, hunion]
/-- Idempotence `relObtuseCone S Q T H * relObtuseCone S Q T H = relObtuseCone S Q T H`. -/
theorem relObtuseCone_mul_self {n : ℕ} (S Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    relObtuseCone S Q T H * relObtuseCone S Q T H = relObtuseCone S Q T H := by
  classical
  rw [relObtuseCone_eq_ite]
  split_ifs
  · norm_num
  · norm_num
/-- Orthogonality of acute and obtuse relative cones on every proper inclusion `S ⊂ Q`. -/
theorem relAcuteCone_mul_relObtuseCone_eq_zero {n : ℕ} {S Q : Finset (Fin n)} (hsub : S ⊆ Q)
    (hne : S ≠ Q) (T H : Fin n → ℝ) :
    relAcuteCone S Q T H * relObtuseCone S Q T H = 0 := by
  classical
  rw [relAcuteCone_eq_ite, relObtuseCone_eq_ite]
  rcases Finset.nonempty_iff_ne_empty.mpr (fun hemp =>
    hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))) with ⟨i₀, hi₀⟩
  split_ifs with ha ho
  · exact False.elim (not_lt_of_ge (ho i₀ hi₀) (ha i₀ hi₀))
  · norm_num
  · norm_num
  · norm_num
/-- Subset-difference binomial factorization over `Q.powerset` in any commutative ring. -/
theorem sum_powerset_prod_sdiff {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (Q : Finset α) (u v : α → R) :
    ∑ S ∈ Q.powerset, (∏ i ∈ S, u i) * (∏ i ∈ Q \ S, v i) = ∏ i ∈ Q, (u i + v i) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a Q ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint Q.powerset (Q.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr (fun S hS himg => by
        rcases Finset.mem_image.mp himg with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a U)))
    have hinj : Set.InjOn (insert a) (Q.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have ha₁ : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
      have ha₂ : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
      have herase : (insert a U₁).erase a = (insert a U₂).erase a := congrArg (·.erase a) heq
      rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at herase
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hleft : ∑ S ∈ Q.powerset, (∏ i ∈ S, u i) * (∏ i ∈ insert a Q \ S, v i) =
        v a * ∑ S ∈ Q.powerset, (∏ i ∈ S, u i) * (∏ i ∈ Q \ S, v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have haQS : a ∉ Q \ S := fun h => ha (Finset.mem_sdiff.mp h).1
      have hsdiff : insert a Q \ S = insert a (Q \ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h, hxS⟩ => h.imp id (fun hxQ => ⟨hxQ, hxS⟩),
          fun h => h.elim (fun hx => ⟨Or.inl hx, hx ▸ haS⟩) (fun ⟨hxQ, hxS⟩ => ⟨Or.inr hxQ, hxS⟩)⟩
      rw [hsdiff, Finset.prod_insert haQS]
      ring
    have hright : ∑ S ∈ Q.powerset, (∏ i ∈ insert a S, u i) * (∏ i ∈ insert a Q \ insert a S, v i) =
        u a * ∑ S ∈ Q.powerset, (∏ i ∈ S, u i) * (∏ i ∈ Q \ S, v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have hsdiff : insert a Q \ insert a S = Q \ S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨h, hna, hxS⟩ => ⟨h.resolve_left hna, hxS⟩,
          fun ⟨hxQ, hxS⟩ => ⟨Or.inr hxQ, fun hxa => ha (hxa ▸ hxQ), hxS⟩⟩
      rw [Finset.prod_insert haS, hsdiff]
      ring
    rw [hleft, hright, ih, Finset.prod_insert ha]
    ring
/-- Parabolic Möbius inversion over `Q.powerset`: `∑_{S ⊆ Q} (-1)^(|Q \ S|) = 1_{Q = ∅}`. -/
theorem sum_powerset_relArthurSign {n : ℕ} (Q : Finset (Fin n)) :
    ∑ S ∈ Q.powerset, relArthurSign S Q = if Q = ∅ then 1 else 0 := by
  have h := sum_powerset_prod_sdiff Q (fun _ => (1 : ℤ)) (fun _ => (-1 : ℤ))
  have hlhs : (∑ S ∈ Q.powerset, (∏ _i ∈ S, (1 : ℤ)) * (∏ _i ∈ Q \ S, (-1 : ℤ))) =
      ∑ S ∈ Q.powerset, relArthurSign S Q :=
    Finset.sum_congr rfl (fun S _ => by simp [relArthurSign])
  rw [hlhs] at h
  rw [h]
  split_ifs with hQ
  · subst hQ
    simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hQ with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero hi₀ (by norm_num)
/-- Interval powerset `{S | R ⊆ S ∧ S ⊆ Q}` parameterized as `(Q \ R).powerset.image (R ∪ ·)`. -/
def parabolicInterval {n : ℕ} (R Q : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Q \ R).powerset.image (fun U => R ∪ U)
/-- Membership in `parabolicInterval R Q` when `R ⊆ Q` is equivalent to `R ⊆ S ∧ S ⊆ Q`. -/
theorem mem_parabolicInterval_iff {n : ℕ} {R Q S : Finset (Fin n)} (hRQ : R ⊆ Q) :
    S ∈ parabolicInterval R Q ↔ R ⊆ S ∧ S ⊆ Q := by
  unfold parabolicInterval
  rw [Finset.mem_image]
  refine ⟨?_, fun ⟨hRS, hSQ⟩ => ⟨S \ R,
    Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSQ (Finset.Subset.refl R)),
    Finset.union_sdiff_of_subset hRS⟩⟩
  rintro ⟨U, hU, rfl⟩
  exact ⟨Finset.subset_union_left,
    Finset.union_subset hRQ ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)⟩
private theorem injOn_union_sdiff {n : ℕ} (R Q : Finset (Fin n)) :
    Set.InjOn (fun U => R ∪ U) ((Q \ R).powerset : Set (Finset (Fin n))) := by
  intro U₁ hU₁ U₂ hU₂ heq
  have hd₁ : Disjoint R U₁ := Finset.disjoint_left.mpr (fun _ hxR hxU₁ =>
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₁ hxU₁)).2 hxR)
  have hd₂ : Disjoint R U₂ := Finset.disjoint_left.mpr (fun _ hxR hxU₂ =>
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₂ hxU₂)).2 hxR)
  have hs : (R ∪ U₁) \ R = (R ∪ U₂) \ R := congrArg (· \ R) heq
  rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hs
/-- Reindexing of sums over `parabolicInterval R Q` along `U ∈ (Q \ R).powerset`. -/
theorem sum_parabolicInterval {M : Type*} [AddCommMonoid M] {n : ℕ} (R Q : Finset (Fin n))
    (f : Finset (Fin n) → M) :
    ∑ S ∈ parabolicInterval R Q, f S = ∑ U ∈ (Q \ R).powerset, f (R ∪ U) :=
  Finset.sum_image (injOn_union_sdiff R Q)
/-- Upper-interval parabolic Möbius inversion: `∑_{R ⊆ S ⊆ Q} (-1)^(|Q \ S|) = 1_{R = Q}`. -/
theorem sum_interval_relArthurSign {n : ℕ} {R Q : Finset (Fin n)} (hRQ : R ⊆ Q) :
    ∑ S ∈ parabolicInterval R Q, relArthurSign S Q = if R = Q then 1 else 0 := by
  rw [sum_parabolicInterval]
  have hcongr : ∑ U ∈ (Q \ R).powerset, relArthurSign (R ∪ U) Q =
      ∑ U ∈ (Q \ R).powerset, relArthurSign U (Q \ R) :=
    Finset.sum_congr rfl (fun U _ => by simp [relArthurSign, sdiff_union_eq_sdiff_sdiff])
  rw [hcongr, sum_powerset_relArthurSign]
  have heq : (Q \ R = ∅) ↔ R = Q := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hQR => Finset.Subset.antisymm hRQ hQR, fun h => h ▸ Finset.Subset.refl R⟩
  simp [heq]
/-- Langlands's chamber partition of unity over `parabolicInterval R Q`. -/
theorem langlands_cone_partition_of_unity {n : ℕ} (R Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    ∑ S ∈ parabolicInterval R Q, relObtuseCone R S T H * relAcuteCone S Q T H = 1 := by
  rw [sum_parabolicInterval]
  have hrew : ∑ U ∈ (Q \ R).powerset, relObtuseCone R (R ∪ U) T H * relAcuteCone (R ∪ U) Q T H =
      ∑ U ∈ (Q \ R).powerset, (∏ i ∈ U, if H i ≤ T i then (1 : ℝ) else 0) *
        (∏ i ∈ (Q \ R) \ U, if T i < H i then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun U hU => ?_)
    unfold relObtuseCone relAcuteCone
    have hd : Disjoint R U := Finset.disjoint_left.mpr (fun _ hxR hxU =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2 hxR)
    rw [Finset.union_sdiff_cancel_left hd, sdiff_union_eq_sdiff_sdiff]
  rw [hrew, sum_powerset_prod_sdiff]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rcases lt_or_ge (T i) (H i) with hlt | hge
  · simp [hlt, not_le.mpr hlt]
  · simp [hge, not_lt.mpr hge]
/-- Langlands's alternating cone inversion `∑ (-1)^(|Q \ S|) \widehat{\tau} = \overline{\tau}`. -/
theorem langlands_alternating_cone_inversion {n : ℕ} (R Q : Finset (Fin n)) (T H : Fin n → ℝ) :
    ∑ S ∈ parabolicInterval R Q, (relArthurSign S Q : ℝ) * relAcuteCone S Q T H =
      relObtuseCone R Q T H := by
  rw [sum_parabolicInterval]
  have hrew : ∑ U ∈ (Q \ R).powerset, (relArthurSign (R ∪ U) Q : ℝ) * relAcuteCone (R ∪ U) Q T H =
      ∑ U ∈ (Q \ R).powerset, (∏ _i ∈ U, (1 : ℝ)) *
        (∏ i ∈ (Q \ R) \ U, -(if T i < H i then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun U _ => ?_)
    unfold relArthurSign relAcuteCone
    rw [sdiff_union_eq_sdiff_sdiff, Finset.prod_const_one, one_mul, Finset.prod_neg]
    push_cast
    ring
  rw [hrew, sum_powerset_prod_sdiff]
  unfold relObtuseCone
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rcases lt_or_ge (T i) (H i) with hlt | hge
  · simp [hlt, not_le.mpr hlt]
  · simp [hge, not_lt.mpr hge]

/-! ### 2. Arthur Truncation, Projection Theorem, and Mixed Jacquet–Rallis / Bessel Kernels -/

/-- Rank-`n` parabolic constant-term family `K_S` paired with simple-coroot heights `H ∈ ℝ^n`. -/
structure ParabolicKernel (n : ℕ) (V : Type*) where
  /-- Constant term `K_S` along the standard parabolic subgroup indexed by `S ⊆ Fin n`. -/
  term : Finset (Fin n) → V
  /-- Harish-Chandra simple-coroot height vector `H(x) ∈ ℝ^n`. -/
  height : Fin n → ℝ
/-- Extensionality for `ParabolicKernel`. -/
@[scoped ext] theorem parabolicKernel_ext {n : ℕ} {V : Type*} {K₁ K₂ : ParabolicKernel n V}
    (hterm : K₁.term = K₂.term) (hheight : K₁.height = K₂.height) : K₁ = K₂ :=
  match K₁, K₂, hterm, hheight with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Predicate expressing that all proper parabolic constant terms `S ≠ univ` vanish. -/
def IsCuspidalKernel {n : ℕ} {V : Type*} [Zero V] (K : ParabolicKernel n V) : Prop :=
  ∀ S : Finset (Fin n), S ≠ Finset.univ → K.term S = 0
/-- Predicate expressing that the height vector lies strictly deep inside the acute cone `T < H`. -/
def IsDeepAcutePoint {n : ℕ} {V : Type*} (T : Fin n → ℝ) (K : ParabolicKernel n V) : Prop :=
  ∀ i : Fin n, T i < K.height i
/-- Relative Arthur–Langlands truncation `\Lambda^{T, Q} K` along a standard parabolic `Q`. -/
noncomputable def relArthurTruncate {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : Finset (Fin n)) (T H : Fin n → ℝ) (K : Finset (Fin n) → V) : V :=
  ∑ S ∈ Q.powerset, ((relArthurSign S Q : ℝ) * relAcuteCone S Q T H) • K S
/-- Full Arthur–Langlands truncation `\Lambda^T K` on a `ParabolicKernel n V`. -/
noncomputable def arthurTruncate {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin n → ℝ) (K : ParabolicKernel n V) : V :=
  relArthurTruncate Finset.univ T K.height K.term
/-- Parabolic constant-term family `Q ↦ (\Lambda^T K)_Q` of the Arthur-truncated kernel. -/
noncomputable def arthurTruncateFamily {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T H : Fin n → ℝ) (K : Finset (Fin n) → V) (Q : Finset (Fin n)) : V :=
  ∑ R : Finset (Fin n), ((arthurSign n R : ℝ) * acuteCone R T H) • K (R ∩ Q)
/-- `𝕜`-linear map bundling `arthurTruncateFamily T H` over any `RCLike` scalar field `𝕜`. -/
noncomputable def arthurTruncateLinearMap {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (T H : Fin n → ℝ) : (Finset (Fin n) → V) →ₗ[𝕜] (Finset (Fin n) → V) where
  toFun := arthurTruncateFamily T H
  map_add' K₁ K₂ := by
    ext Q
    simp [arthurTruncateFamily, smul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext Q
    simp only [arthurTruncateFamily, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [← algebraMap_smul 𝕜 ((arthurSign n R : ℝ) * acuteCone R T H) (K (R ∩ Q))]
    rw [← algebraMap_smul 𝕜 ((arthurSign n R : ℝ) * acuteCone R T H) (c • K (R ∩ Q)), smul_comm]
/-- Evaluating `arthurTruncateFamily` at `Finset.univ` recovers `relArthurTruncate Finset.univ`. -/
@[scoped simp] theorem arthurTruncateFamily_univ {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T H : Fin n → ℝ) (K : Finset (Fin n) → V) :
    arthurTruncateFamily T H K Finset.univ = relArthurTruncate Finset.univ T H K := by
  unfold arthurTruncateFamily relArthurTruncate acuteCone
  have hp : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S
    simp
  rw [hp]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.inter_univ, relArthurSign_univ]
/-- Cuspidal fixed-point invariance: when proper constant terms vanish, `\Lambda^T K = K_{univ}`. -/
theorem arthurTruncate_of_isCuspidal {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin n → ℝ) {K : ParabolicKernel n V} (hcusp : IsCuspidalKernel K) :
    arthurTruncate T K = K.term Finset.univ := by
  unfold arthurTruncate relArthurTruncate
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hne
    rw [hcusp S hne, smul_zero]
  · exact fun hnot => False.elim (hnot (Finset.mem_powerset.mpr (Finset.subset_univ _)))
/-- Pure Eisenstein tail cancellation: if `K_S = v₀` and `T < H` (`n ≥ 1`), `\Lambda^T K = 0`. -/
theorem arthurTruncate_const_eq_zero_of_deep {n : ℕ} (hn : 1 ≤ n) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (T : Fin n → ℝ) (K : ParabolicKernel n V) (v₀ : V)
    (hconst : ∀ S : Finset (Fin n), K.term S = v₀) (hdeep : IsDeepAcutePoint T K) :
    arthurTruncate T K = 0 := by
  unfold arthurTruncate relArthurTruncate
  have hcone : ∀ S : Finset (Fin n), relAcuteCone S Finset.univ T K.height = 1 :=
    fun S => Finset.prod_eq_one (fun i _ => by simp [hdeep i])
  have hrew : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      ((relArthurSign S Finset.univ : ℝ) * relAcuteCone S Finset.univ T K.height) • K.term S =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (relArthurSign S Finset.univ : ℝ)) • v₀ := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [hcone S, mul_one, hconst S]
  rw [hrew]
  have hcast : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (relArthurSign S Finset.univ : ℝ)) =
      ((∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, relArthurSign S Finset.univ : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, sum_powerset_relArthurSign]
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    intro hemp
    have hcard : (Finset.univ : Finset (Fin n)).card = 0 := by rw [hemp, Finset.card_empty]
    simp at hcard
    omega
  simp [hne]
private theorem union_inter_and_sdiff {n : ℕ} {S E Q : Finset (Fin n)}
    (hS : S ⊆ Q) (hE : E ⊆ Finset.univ \ Q) : (S ∪ E) ∩ Q = S ∧ (S ∪ E) \ Q = E := by
  have hd : Disjoint E Q := Finset.disjoint_left.mpr (fun _ hxE hxQ =>
    (Finset.mem_sdiff.mp (hE hxE)).2 hxQ)
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxQ⟩ => hx.resolve_right (fun hxE => Finset.disjoint_left.mp hd hxE hxQ),
      fun hxS => ⟨Or.inl hxS, hS hxS⟩⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxQ⟩ => hx.resolve_left (fun hxS => hxQ (hS hxS)),
      fun hxE => ⟨Or.inr hxE, fun hxQ => Finset.disjoint_left.mp hd hxE hxQ⟩⟩
/-- Arthur's constant-term factorization `(\Lambda^T K)_Q = \overline{\tau}_Q • \Lambda^{T,Q} K`. -/
theorem arthurTruncateFamily_eq_obtuse_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T H : Fin n → ℝ) (K : Finset (Fin n) → V) (Q : Finset (Fin n)) :
    arthurTruncateFamily T H K Q = obtuseCone Q T H • relArthurTruncate Q T H K := by
  unfold arthurTruncateFamily obtuseCone relArthurTruncate acuteCone
  let Qc : Finset (Fin n) := Finset.univ \ Q
  have hbij : ∑ R : Finset (Fin n),
      ((arthurSign n R : ℝ) * relAcuteCone R Finset.univ T H) • K (R ∩ Q) =
      ∑ p ∈ Q.powerset ×ˢ Qc.powerset,
        ((arthurSign n (p.1 ∪ p.2) : ℝ) * relAcuteCone (p.1 ∪ p.2) Finset.univ T H) •
          K ((p.1 ∪ p.2) ∩ Q) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hS₁, hE₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hS₂, hE₂⟩
      rcases union_inter_and_sdiff (Finset.mem_powerset.mp hS₁)
        (Finset.mem_powerset.mp hE₁) with ⟨hi₁, hs₁⟩
      rcases union_inter_and_sdiff (Finset.mem_powerset.mp hS₂)
        (Finset.mem_powerset.mp hE₂) with ⟨hi₂, hs₂⟩
      exact Prod.ext (by rw [← hi₁, ← hi₂, heq]) (by rw [← hs₁, ← hs₂, heq])
    · intro R _
      refine ⟨(R ∩ Q, R \ Q), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        Finset.inter_subset_right, Finset.mem_powerset.mpr (fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)⟩, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  rw [hbij, Finset.sum_product]
  have houter : ∀ S ∈ Q.powerset, (∑ E ∈ Qc.powerset,
      ((arthurSign n (S ∪ E) : ℝ) * relAcuteCone (S ∪ E) Finset.univ T H) • K ((S ∪ E) ∩ Q)) =
      relObtuseCone Q Finset.univ T H •
        (((relArthurSign S Q : ℝ) * relAcuteCone S Q T H) • K S) := by
    intro S hS
    have hsubS : S ⊆ Q := Finset.mem_powerset.mp hS
    have hstep : (∑ E ∈ Qc.powerset,
        ((arthurSign n (S ∪ E) : ℝ) * relAcuteCone (S ∪ E) Finset.univ T H) • K ((S ∪ E) ∩ Q)) =
        (∑ E ∈ Qc.powerset,
          (relArthurSign (Q ∪ E) Finset.univ : ℝ) * relAcuteCone (Q ∪ E) Finset.univ T H) •
          (((relArthurSign S Q : ℝ) * relAcuteCone S Q T H) • K S) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hsubE : E ⊆ Qc := Finset.mem_powerset.mp hE
      have hint := (union_inter_and_sdiff hsubS hsubE).1
      have hdEQ : Disjoint E Q := Finset.disjoint_left.mpr (fun _ hxE hxQ =>
        (Finset.mem_sdiff.mp (hsubE hxE)).2 hxQ)
      have hsd1 : Finset.univ \ (S ∪ E) = (Finset.univ \ (Q ∪ E)) ∪ (Q \ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
        refine ⟨fun ⟨hxS, hxE⟩ => if hxQ : x ∈ Q then Or.inr ⟨hxQ, hxS⟩ else Or.inl ⟨hxQ, hxE⟩, ?_⟩
        rintro (⟨hxQ, hxE⟩ | ⟨hxQ, hxS⟩)
        · exact ⟨fun hxS => hxQ (hsubS hxS), hxE⟩
        · exact ⟨hxS, fun hxE => Finset.disjoint_left.mp hdEQ hxE hxQ⟩
      have hd_parts : Disjoint (Finset.univ \ (Q ∪ E)) (Q \ S) :=
        Finset.disjoint_left.mpr (fun _ hx1 hx2 =>
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_left E (Finset.mem_sdiff.mp hx2).1))
      have hsign : (arthurSign n (S ∪ E) : ℝ) =
          (relArthurSign (Q ∪ E) Finset.univ : ℝ) * (relArthurSign S Q : ℝ) := by
        rw [← relArthurSign_univ]
        norm_cast
        unfold relArthurSign
        rw [← pow_add, hsd1, Finset.card_union_of_disjoint hd_parts]
      have hcone : relAcuteCone (S ∪ E) Finset.univ T H =
          relAcuteCone (Q ∪ E) Finset.univ T H * relAcuteCone S Q T H := by
        unfold relAcuteCone
        rw [hsd1, Finset.prod_union hd_parts]
      rw [hint, hsign, hcone, smul_smul]
      exact congrArg (· • K S) (by ring)
    rw [hstep]
    have hinv := langlands_alternating_cone_inversion Q Finset.univ T H
    rw [sum_parabolicInterval] at hinv
    rw [hinv]
  rw [Finset.sum_congr rfl houter, ← Finset.smul_sum]
/-- Proper acute-cone vanishing: for `Q ≠ univ`, `acuteCone Q T H • (\Lambda^T K)_Q = 0`. -/
theorem acuteCone_smul_arthurTruncateFamily_eq_zero {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (T H : Fin n → ℝ) (K : Finset (Fin n) → V)
    {Q : Finset (Fin n)} (hne : Q ≠ Finset.univ) :
    acuteCone Q T H • arthurTruncateFamily T H K Q = 0 := by
  rw [arthurTruncateFamily_eq_obtuse_smul, smul_smul]
  unfold acuteCone obtuseCone
  rw [relAcuteCone_mul_relObtuseCone_eq_zero (Finset.subset_univ Q) hne T H, zero_smul]
/-- Unconditional idempotence `\Lambda^T (\Lambda^T K) = \Lambda^T K` (Arthur 1980, Lemma 1.5). -/
theorem arthurTruncateFamily_idem {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T H : Fin n → ℝ) (K : Finset (Fin n) → V) :
    arthurTruncateFamily T H (arthurTruncateFamily T H K) = arthurTruncateFamily T H K := by
  ext P
  rw [arthurTruncateFamily_eq_obtuse_smul]
  unfold relArthurTruncate
  rw [Finset.sum_eq_single P]
  · simp only [relArthurSign_self, Int.cast_one, relAcuteCone_self, mul_one, one_smul]
    rw [arthurTruncateFamily_eq_obtuse_smul, smul_smul]
    unfold obtuseCone
    rw [relObtuseCone_mul_self]
  · intro S hSP hne
    have hsub : S ⊆ P := Finset.mem_powerset.mp hSP
    rw [arthurTruncateFamily_eq_obtuse_smul]
    rcases sdiff_disjoint_and_union hsub (Finset.subset_univ P) with ⟨hd, hu⟩
    have hsplit : obtuseCone S T H = relObtuseCone S P T H * obtuseCone P T H := by
      unfold obtuseCone relObtuseCone
      rw [← hu, Finset.prod_union hd, mul_comm]
    rw [hsplit, smul_smul]
    have hzero : ((relArthurSign S P : ℝ) * relAcuteCone S P T H) *
        (relObtuseCone S P T H * obtuseCone P T H) = 0 := by
      calc ((relArthurSign S P : ℝ) * relAcuteCone S P T H) *
            (relObtuseCone S P T H * obtuseCone P T H)
          = (relArthurSign S P : ℝ) * (relAcuteCone S P T H * relObtuseCone S P T H) *
              obtuseCone P T H := by ring
        _ = 0 := by
          rw [relAcuteCone_mul_relObtuseCone_eq_zero hsub hne T H]
          ring
    rw [hzero, zero_smul]
  · exact fun hnot => False.elim (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl P)))
/-- Linear-map projection law `L ∘ₗ L = L` for `arthurTruncateLinearMap`. -/
theorem arthurTruncateLinearMap_comp_self {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (T H : Fin n → ℝ) :
    (arthurTruncateLinearMap T H : (Finset (Fin n) → V) →ₗ[𝕜] (Finset (Fin n) → V)) ∘ₗ
        arthurTruncateLinearMap T H = arthurTruncateLinearMap T H :=
  LinearMap.ext (fun K => arthurTruncateFamily_idem T H K)
/-- Standard antidiagonal Hermitian Witt involution `J_m` of size `m × m`. -/
def wittInvolution (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i.val + j.val + 1 = m then 1 else 0
/-- The antidiagonal Witt matrix `wittInvolution m` is Hermitian (`Jᴴ = J`). -/
@[scoped simp] theorem wittInvolution_conjTranspose (m : ℕ) :
    (wittInvolution m)ᴴ = wittInvolution m := by
  ext i j
  simp only [Matrix.conjTranspose_apply, wittInvolution]
  by_cases h : j.val + i.val + 1 = m
  · have h' : i.val + j.val + 1 = m := by omega
    simp [h, h']
  · have h' : i.val + j.val + 1 ≠ m := by omega
    simp [h, h']
/-- The antidiagonal Witt matrix `wittInvolution m` is involutive (`J * J = 1`). -/
@[scoped simp] theorem wittInvolution_mul_self (m : ℕ) :
    wittInvolution m * wittInvolution m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hk_bound : i.val < m := i.isLt
  let k₀ : Fin m := ⟨m - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [wittInvolution]
    have hi : i.val + k₀.val + 1 = m := by
      change i.val + (m - 1 - i.val) + 1 = m
      omega
    by_cases hij : i = j
    · subst hij
      have hj : k₀.val + i.val + 1 = m := by
        change (m - 1 - i.val) + i.val + 1 = m
        omega
      simp [hi, hj]
    · have hj : k₀.val + j.val + 1 ≠ m := fun heq => hij (Fin.ext (by
        have hval : (m - 1 - i.val) + j.val + 1 = m := heq
        omega))
      simp [hi, hj, hij]
  · intro k _ hkne
    simp only [wittInvolution]
    have hi : i.val + k.val + 1 ≠ m := fun heq => hkne (Fin.ext (by
      change k.val = m - 1 - i.val
      omega))
    simp [hi]
  · exact fun hnot => False.elim (hnot (Finset.mem_univ k₀))
/-- Every antidiagonal Witt matrix `wittInvolution m` has unit determinant `IsUnit J.det`. -/
theorem isUnit_det_wittInvolution (m : ℕ) : IsUnit (wittInvolution m).det := by
  refine isUnit_iff_exists_inv.mpr ⟨(wittInvolution m).det, ?_⟩
  rw [← Matrix.det_mul, wittInvolution_mul_self, Matrix.det_one]
/-- Mixed relative trace kernel pairing Jacquet–Rallis, unitary Bessel, and Siegel decay data. -/
structure MixedRtfKernel (n r : ℕ) (V : Type*) where
  /-- Rank-`n` linear Jacquet–Rallis parabolic constant-term family on `GL_{n+1} × GL_n`. -/
  linearParabolic : ParabolicKernel n V
  /-- Witt-rank-`r` unitary Bessel parabolic constant-term family on `U(V_{n+1}) × U(V_n)`. -/
  unitaryParabolic : ParabolicKernel r V
  /-- Contraction ratios along the `n` simple-root Siegel shells after truncation. -/
  siegelDecay : Fin n → ℝ
/-- Extensionality for `MixedRtfKernel`. -/
@[scoped ext] theorem mixedRtfKernel_ext {n r : ℕ} {V : Type*} {M₁ M₂ : MixedRtfKernel n r V}
    (hlin : M₁.linearParabolic = M₂.linearParabolic)
    (huni : M₁.unitaryParabolic = M₂.unitaryParabolic)
    (hsieg : M₁.siegelDecay = M₂.siegelDecay) : M₁ = M₂ :=
  match M₁, M₂, hlin, huni, hsieg with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Contractive Siegel-decay predicate coupled with positive Harish-Chandra root heights. -/
def IsContractiveSiegel {n r : ℕ} {V : Type*} (M : MixedRtfKernel n r V) : Prop :=
  (∀ i : Fin n, |M.siegelDecay i| < 1) ∧ (∀ i : Fin n, 0 < M.linearParabolic.height i) ∧
    (∀ j : Fin r, 0 < M.unitaryParabolic.height j)
/-- Mixed endoscopic truncation defect `\Lambda^{T_L} K_L - \Lambda^{T_U} K_U`. -/
noncomputable def mixedTruncateDefect {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (TL : Fin n → ℝ) (TU : Fin r → ℝ) (M : MixedRtfKernel n r V) : V :=
  arthurTruncate TL M.linearParabolic - arthurTruncate TU M.unitaryParabolic
/-- Single-wall geometric Siegel shell `m ↦ C * r^m` bounding truncated kernel decay. -/
def geometricShell (C r : ℝ) (m : ℕ) : ℝ := C * r ^ m
/-- Exponential Siegel shell `m ↦ C * exp(-δ * (T + m))` along a root wall at depth `T`. -/
noncomputable def expDecayShell (C δ T : ℝ) (m : ℕ) : ℝ := C * Real.exp (-δ * (T + (m : ℝ)))
/-- Multi-wall rank-`n` closed Siegel sum `∏ i, (1 - r_i)⁻¹` on a `MixedRtfKernel`. -/
noncomputable def multiWallSiegelBound {n r : ℕ} {V : Type*} (M : MixedRtfKernel n r V) : ℝ :=
  ∏ i : Fin n, (1 - M.siegelDecay i)⁻¹
/-- Absolute norm summability of `geometricShell C r` whenever `|r| < 1`. -/
theorem summable_norm_geometricShell (C r : ℝ) (hr : |r| < 1) :
    Summable (fun m : ℕ => ‖geometricShell C r m‖) :=
  ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |C|).congr
    (fun m => by simp [geometricShell, Real.norm_eq_abs])
/-- Exact `HasSum (geometricShell C r) (C * (1 - r)⁻¹)` and `1 - r ≠ 0` when `|r| < 1`. -/
theorem hasSum_geometricShell (C r : ℝ) (hr : |r| < 1) :
    1 - r ≠ 0 ∧ HasSum (geometricShell C r) (C * (1 - r)⁻¹) :=
  ⟨sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hr).2), (hasSum_geometric_of_abs_lt_one hr).mul_left C⟩
/-- Exact `HasSum` and `1 - exp(-δ) ≠ 0` for `expDecayShell C δ T` at spectral gap `0 < δ`. -/
theorem hasSum_expDecayShell (C δ T : ℝ) (hδ : 0 < δ) :
    1 - Real.exp (-δ) ≠ 0 ∧
      HasSum (expDecayShell C δ T) (C * Real.exp (-δ * T) * (1 - Real.exp (-δ))⁻¹) := by
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_nonneg : 0 ≤ Real.exp (-δ) := le_of_lt (Real.exp_pos (-δ))
  refine ⟨sub_ne_zero.mpr (ne_of_gt hexp_lt), ?_⟩
  refine ((hasSum_geometric_of_lt_one hexp_nonneg hexp_lt).mul_left
    (C * Real.exp (-δ * T))).congr_fun (fun m => ?_)
  unfold expDecayShell
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring
private theorem tendsto_prod_finset {α β R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousMul R] {l : Filter β} (s : Finset α) {f : α → β → R} {g : α → R}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun b => ∏ i ∈ s, f i b) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
private theorem tendsto_sum_finset {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter β} (s : Finset α) {f : α → β → E} {g : α → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun b => ∑ i ∈ s, f i b) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
/-- Multi-wall rank-`n` Siegel box limit converging to `multiWallSiegelBound M` as `N → ∞`. -/
theorem tendsto_multiWallSiegel_box {n r : ℕ} {V : Type*} (M : MixedRtfKernel n r V)
    (hcontr : IsContractiveSiegel M) :
    (∀ i : Fin n, 1 - M.siegelDecay i ≠ 0) ∧
      Filter.Tendsto (fun N : ℕ => ∏ i : Fin n, ∑ k ∈ Finset.range N, (M.siegelDecay i) ^ k)
        Filter.atTop (nhds (multiWallSiegelBound M)) :=
  ⟨fun i => sub_ne_zero.mpr (ne_of_gt (abs_lt.mp (hcontr.1 i)).2),
    tendsto_prod_finset Finset.univ (fun i _ =>
      (hasSum_geometric_of_abs_lt_one (hcontr.1 i)).tendsto_sum_nat)⟩

/-! ### 3. Exponential-Polynomial Algebra and Chaudouard–Zydor Constant-Term Isolation -/

/-- Polynomial argument translation `P(X + c)` over any commutative semiring `R`. -/
noncomputable def shiftPoly {R : Type*} [CommSemiring R] (c : R) (P : Polynomial R) :
    Polynomial R := P.comp (Polynomial.X + Polynomial.C c)
/-- Shifting by `0` is the identity on `Polynomial R`. -/
@[scoped simp] theorem shiftPoly_zero {R : Type*} [CommSemiring R] (P : Polynomial R) :
    shiftPoly (0 : R) P = P := by simp [shiftPoly]
/-- Shifting a constant polynomial `C a` returns `C a`. -/
@[scoped simp] theorem shiftPoly_C {R : Type*} [CommSemiring R] (c a : R) :
    shiftPoly c (Polynomial.C a) = Polynomial.C a := by simp [shiftPoly]
/-- Shifting `X` by `c` returns `X + C c`. -/
@[scoped simp] theorem shiftPoly_X {R : Type*} [CommSemiring R] (c : R) :
    shiftPoly c Polynomial.X = Polynomial.X + Polynomial.C c := by simp [shiftPoly]
/-- Evaluation of `shiftPoly c P` at `x` equals `P.eval (x + c)`. -/
@[scoped simp] theorem eval_shiftPoly {R : Type*} [CommSemiring R] (c x : R) (P : Polynomial R) :
    (shiftPoly c P).eval x = P.eval (x + c) := by simp [shiftPoly, Polynomial.eval_comp]
/-- Additivity of `shiftPoly c`. -/
@[scoped simp] theorem shiftPoly_add {R : Type*} [CommSemiring R] (c : R) (P Q : Polynomial R) :
    shiftPoly c (P + Q) = shiftPoly c P + shiftPoly c Q := by simp [shiftPoly, Polynomial.add_comp]
/-- Multiplicativity of `shiftPoly c`. -/
@[scoped simp] theorem shiftPoly_mul {R : Type*} [CommSemiring R] (c : R) (P Q : Polynomial R) :
    shiftPoly c (P * Q) = shiftPoly c P * shiftPoly c Q := by simp [shiftPoly, Polynomial.mul_comp]
/-- Additive group-action cocycle law `shiftPoly c₁ (shiftPoly c₂ P) = shiftPoly (c₁ + c₂) P`. -/
theorem shiftPoly_shiftPoly {R : Type*} [CommSemiring R] (c₁ c₂ : R) (P : Polynomial R) :
    shiftPoly c₁ (shiftPoly c₂ P) = shiftPoly (c₁ + c₂) P := by
  unfold shiftPoly
  rw [Polynomial.comp_assoc]
  congr 1
  simp [add_assoc]
/-- Over `[Field K] [CharZero K]`, `shiftPoly c P = P` (`c ≠ 0`) forces `P = C (P.eval 0)`. -/
theorem eq_C_eval_zero_of_shiftPoly_eq {K : Type*} [Field K] [CharZero K] {P : Polynomial K}
    {c : K} (hc : c ≠ 0) (hinv : shiftPoly c P = P) : P = Polynomial.C (P.eval 0) := by
  have heval_step : ∀ k : ℕ, P.eval ((k : K) * c) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcast : ((k + 1 : ℕ) : K) * c = (k : K) * c + c := by
        push_cast
        ring
      rw [hcast, ← eval_shiftPoly c ((k : K) * c) P, hinv, ih]
  let Q : Polynomial K := P - Polynomial.C (P.eval 0)
  have hroot : ∀ k : ℕ, Q.IsRoot ((k : K) * c) := fun k => by
    simp [Q, Polynomial.IsRoot, heval_step k]
  have hinj : Function.Injective (fun k : ℕ => (k : K) * c) :=
    fun _ _ hab => Nat.cast_injective (mul_right_cancel₀ hc hab)
  have hinf_roots : {x : K | Q.IsRoot x}.Infinite := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact hroot k
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot Q hinf_roots)
/-- Biconditional characterization of nonzero shift-invariance over `[Field K] [CharZero K]`. -/
theorem shiftPoly_eq_self_iff {K : Type*} [Field K] [CharZero K] (P : Polynomial K) {c : K}
    (hc : c ≠ 0) : shiftPoly c P = P ↔ P = Polynomial.C (P.eval 0) :=
  ⟨eq_C_eval_zero_of_shiftPoly_eq hc, fun hC => by rw [hC, shiftPoly_C]⟩
/-- Complex exponential-polynomial ray `F(t) = P_0(t) + ∑_{i : Fin m} P_i(t) e^{μ_i t}`. -/
structure ExpPolyRay (m : ℕ) where
  /-- Polynomial part `P_0 ∈ ℂ[X]` attached to the zero exponent `μ = 0`. -/
  zeroPoly : Polynomial ℂ
  /-- Real directional exponents `μ_i ∈ ℝ` along the Weyl chamber ray. -/
  exponent : Fin m → ℝ
  /-- Complex polynomial amplitudes `P_i ∈ ℂ[X]` attached to the modes `e^{μ_i t}`. -/
  coeff : Fin m → Polynomial ℂ
/-- Extensionality for `ExpPolyRay`. -/
@[scoped ext] theorem expPolyRay_ext {m : ℕ} {F₁ F₂ : ExpPolyRay m}
    (hz : F₁.zeroPoly = F₂.zeroPoly) (he : F₁.exponent = F₂.exponent)
    (hc : F₁.coeff = F₂.coeff) : F₁ = F₂ :=
  match F₁, F₂, hz, he, hc with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Analytic evaluation `t ↦ P_0(t) + ∑_i P_i(t) e^{μ_i t}` of an `ExpPolyRay m` at `t ∈ ℝ`. -/
noncomputable def evalExpRay {m : ℕ} (F : ExpPolyRay m) (t : ℝ) : ℂ :=
  F.zeroPoly.eval (t : ℂ) +
    ∑ i : Fin m, (F.coeff i).eval (t : ℂ) * Complex.ofReal (Real.exp (F.exponent i * t))
/-- Isolated zero-exponent constant term `P_0(0) ∈ ℂ` of an `ExpPolyRay`. -/
noncomputable def zeroModeConst {m : ℕ} (F : ExpPolyRay m) : ℂ := F.zeroPoly.eval 0
/-- Scalar multiplication `c • F` on `ExpPolyRay m`. -/
noncomputable def smulExpRay {m : ℕ} (c : ℂ) (F : ExpPolyRay m) : ExpPolyRay m :=
  { zeroPoly := Polynomial.C c * F.zeroPoly, exponent := F.exponent,
    coeff := fun i => Polynomial.C c * F.coeff i }
/-- Mode-concatenation sum `F ⊕ G : ExpPolyRay (m₁ + m₂)` of two exponential-polynomial rays. -/
noncomputable def appendExpRay {m₁ m₂ : ℕ} (F : ExpPolyRay m₁) (G : ExpPolyRay m₂) :
    ExpPolyRay (m₁ + m₂) :=
  { zeroPoly := F.zeroPoly + G.zeroPoly, exponent := Fin.addCases F.exponent G.exponent,
    coeff := Fin.addCases F.coeff G.coeff }
/-- Exact translation action `t ↦ t + t₀` on `ExpPolyRay m`. -/
noncomputable def shiftExpRay {m : ℕ} (t₀ : ℝ) (F : ExpPolyRay m) : ExpPolyRay m :=
  { zeroPoly := shiftPoly (t₀ : ℂ) F.zeroPoly, exponent := F.exponent,
    coeff := fun i => Polynomial.C (Complex.ofReal (Real.exp (F.exponent i * t₀))) *
      shiftPoly (t₀ : ℂ) (F.coeff i) }
/-- Every non-zero mode of `F` has a strictly negative chamber exponent `μ_i < 0`. -/
def HasNegativeExponents {m : ℕ} (F : ExpPolyRay m) : Prop := ∀ i : Fin m, F.exponent i < 0
/-- Predicate stating that `F` has strict spectral gap `δ > 0` (`∀ i, F.exponent i < -δ`). -/
def HasStrictSpectralGap {m : ℕ} (δ : ℝ) (F : ExpPolyRay m) : Prop :=
  0 < δ ∧ ∀ i : Fin m, F.exponent i < -δ
/-- The zero-mode polynomial `P_0` has degree at most `0` (`P_0 = C(P_0(0))`). -/
def IsPureZeroConst {m : ℕ} (F : ExpPolyRay m) : Prop :=
  F.zeroPoly = Polynomial.C (zeroModeConst F)
/-- Evaluation of `smulExpRay c F` scales `evalExpRay F t` by `c`. -/
@[scoped simp] theorem evalExpRay_smul {m : ℕ} (c : ℂ) (F : ExpPolyRay m) (t : ℝ) :
    evalExpRay (smulExpRay c F) t = c * evalExpRay F t := by
  unfold evalExpRay smulExpRay
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)
/-- Constant term of `smulExpRay c F` scales `zeroModeConst F` by `c`. -/
@[scoped simp] theorem zeroModeConst_smul {m : ℕ} (c : ℂ) (F : ExpPolyRay m) :
    zeroModeConst (smulExpRay c F) = c * zeroModeConst F := by simp [zeroModeConst, smulExpRay]
/-- Evaluation of `appendExpRay F G` equals `evalExpRay F t + evalExpRay G t`. -/
@[scoped simp] theorem evalExpRay_append {m₁ m₂ : ℕ} (F : ExpPolyRay m₁) (G : ExpPolyRay m₂)
    (t : ℝ) : evalExpRay (appendExpRay F G) t = evalExpRay F t + evalExpRay G t := by
  unfold evalExpRay appendExpRay
  simp only [Polynomial.eval_add, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  ring
/-- Constant term of `appendExpRay F G` equals `zeroModeConst F + zeroModeConst G`. -/
@[scoped simp] theorem zeroModeConst_append {m₁ m₂ : ℕ} (F : ExpPolyRay m₁) (G : ExpPolyRay m₂) :
    zeroModeConst (appendExpRay F G) = zeroModeConst F + zeroModeConst G := by
  simp [zeroModeConst, appendExpRay]
/-- Translation equivariance: `evalExpRay (shiftExpRay t₀ F) t = evalExpRay F (t + t₀)`. -/
@[scoped simp] theorem evalExpRay_shift {m : ℕ} (t₀ : ℝ) (F : ExpPolyRay m) (t : ℝ) :
    evalExpRay (shiftExpRay t₀ F) t = evalExpRay F (t + t₀) := by
  unfold evalExpRay shiftExpRay
  simp only [eval_shiftPoly, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Complex.ofReal_add]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hexp : F.exponent i * (t + t₀) = F.exponent i * t₀ + F.exponent i * t := by ring
  rw [hexp, Real.exp_add, Complex.ofReal_mul]
  ring
/-- Cocycle law `shiftExpRay t₁ (shiftExpRay t₂ F) = shiftExpRay (t₁ + t₂) F` on `ExpPolyRay m`. -/
theorem shiftExpRay_shiftExpRay {m : ℕ} (t₁ t₂ : ℝ) (F : ExpPolyRay m) :
    shiftExpRay t₁ (shiftExpRay t₂ F) = shiftExpRay (t₁ + t₂) F := by
  apply expPolyRay_ext
  · unfold shiftExpRay
    rw [shiftPoly_shiftPoly, Complex.ofReal_add]
  · rfl
  · ext i
    unfold shiftExpRay
    simp only [shiftPoly_mul, shiftPoly_C, shiftPoly_shiftPoly, Complex.ofReal_add]
    have hexp : F.exponent i * t₁ + F.exponent i * t₂ = F.exponent i * (t₁ + t₂) := by ring
    rw [← mul_assoc, ← Polynomial.C_mul, ← Complex.ofReal_mul, ← Real.exp_add, hexp]
/-- Under `IsPureZeroConst F`, `zeroModeConst (shiftExpRay t₀ F) = zeroModeConst F`. -/
theorem zeroModeConst_shift_of_isPureZeroConst {m : ℕ} {F : ExpPolyRay m}
    (hpure : IsPureZeroConst F) (t₀ : ℝ) :
    zeroModeConst (shiftExpRay t₀ F) = zeroModeConst F := by
  unfold zeroModeConst shiftExpRay
  rw [hpure, shiftPoly_C]
/-- Every complex polynomial `P(t)` multiplied by `e^{μ t}` (`μ < 0`) tends to `0` as `t → +∞`. -/
theorem tendsto_poly_mul_exp_of_neg (P : Polynomial ℂ) {μ : ℝ} (hμ : μ < 0) :
    Filter.Tendsto (fun t : ℝ => P.eval (t : ℂ) * Complex.ofReal (Real.exp (μ * t)))
      Filter.atTop (nhds 0) := by
  have hsum : (fun t : ℝ => P.eval (t : ℂ) * Complex.ofReal (Real.exp (μ * t))) =
      fun t : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ((t : ℂ) ^ k * Complex.ofReal (Real.exp (μ * t))) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsum, show (0 : ℂ) = ∑ _k ∈ Finset.range (P.natDegree + 1), (0 : ℂ) by simp]
  refine tendsto_sum_finset (Finset.range (P.natDegree + 1)) (fun k _ => ?_)
  have hα : 0 < -μ := neg_pos.mpr hμ
  have hα_ne : (-μ : ℝ) ≠ 0 := ne_of_gt hα
  have hreal_lim : Filter.Tendsto (fun t : ℝ => ((-μ) * t) ^ k * Real.exp (-((-μ) * t)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
  have hscaled_real := hreal_lim.const_mul (((-μ) ^ k)⁻¹)
  rw [mul_zero] at hscaled_real
  have hsim : (fun t : ℝ => ((-μ) ^ k)⁻¹ * (((-μ) * t) ^ k * Real.exp (-((-μ) * t)))) =
      fun t : ℝ => t ^ k * Real.exp (μ * t) := by
    ext t
    calc ((-μ) ^ k)⁻¹ * (((-μ) * t) ^ k * Real.exp (-((-μ) * t)))
        = (((-μ) ^ k)⁻¹ * (-μ) ^ k) * (t ^ k * Real.exp (-((-μ) * t))) := by
            rw [mul_pow]
            ring
      _ = t ^ k * Real.exp (μ * t) := by
            rw [inv_mul_cancel₀ (pow_ne_zero k hα_ne), one_mul]
            congr 2
            ring
  rw [hsim] at hscaled_real
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hscaled_real
  rw [Complex.ofReal_zero] at hc
  simpa using (hc.congr (fun t => by simp)).const_mul (P.coeff k)
/-- Under `HasNegativeExponents F`, `evalExpRay F t - P_0(t) → 0` as `t → +∞`. -/
theorem tendsto_evalExpRay_sub_zeroPoly {m : ℕ} {F : ExpPolyRay m}
    (hneg : HasNegativeExponents F) :
    Filter.Tendsto (fun t : ℝ => evalExpRay F t - F.zeroPoly.eval (t : ℂ))
      Filter.atTop (nhds 0) := by
  have heq : (fun t : ℝ => evalExpRay F t - F.zeroPoly.eval (t : ℂ)) = fun t : ℝ =>
      ∑ i : Fin m, (F.coeff i).eval (t : ℂ) * Complex.ofReal (Real.exp (F.exponent i * t)) := by
    ext t
    unfold evalExpRay
    ring
  rw [heq, show (0 : ℂ) = ∑ _i : Fin m, (0 : ℂ) by simp]
  exact tendsto_sum_finset Finset.univ (fun i _ => tendsto_poly_mul_exp_of_neg (F.coeff i) (hneg i))
/-- Any `Q ∈ ℂ[X]` satisfying `Q(t) → 0` along `t → +∞` in `ℝ` vanishes identically (`Q = 0`). -/
theorem eq_zero_of_poly_tendsto_zero_atTop (Q : Polynomial ℂ)
    (htend : Filter.Tendsto (fun t : ℝ => Q.eval (t : ℂ)) Filter.atTop (nhds 0)) : Q = 0 := by
  by_contra hQ
  by_cases hd : Q.natDegree = 0
  · have hC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have heval : (fun t : ℝ => Q.eval (t : ℂ)) = fun _ : ℝ => Q.coeff 0 := by
      ext t
      conv_lhs => rw [hC]
      rw [Polynomial.eval_C]
    rw [heval] at htend
    have hcoeff0 : Q.coeff 0 = 0 :=
      tendsto_nhds_unique (f := fun _ : ℝ => Q.coeff 0) tendsto_const_nhds htend
    exact hQ (by rw [hC, hcoeff0, map_zero])
  · have hd_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hd
    have hinv_c : Filter.Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) Filter.atTop (nhds 0) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
      rw [Complex.ofReal_zero] at hc
      exact hc.congr (fun t => by simp)
    have hpow_inv : Filter.Tendsto (fun t : ℝ => ((t : ℂ))⁻¹ ^ Q.natDegree)
        Filter.atTop (nhds 0) := by
      simpa [zero_pow (Nat.ne_of_gt hd_pos)] using hinv_c.pow Q.natDegree
    have hlhs := hpow_inv.mul htend
    rw [mul_zero] at hlhs
    have hrhs_tend : Filter.Tendsto (fun t : ℝ => Q.coeff Q.natDegree +
        ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * ((t : ℂ))⁻¹ ^ (Q.natDegree - k))
        Filter.atTop (nhds (Q.coeff Q.natDegree +
          ∑ _k ∈ Finset.range Q.natDegree, (0 : ℂ))) := by
      refine tendsto_const_nhds.add (tendsto_sum_finset (Finset.range Q.natDegree) (fun k hk => ?_))
      have hsub_ne : Q.natDegree - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
      have hp0 : Filter.Tendsto (fun t : ℝ => ((t : ℂ))⁻¹ ^ (Q.natDegree - k))
          Filter.atTop (nhds 0) := by simpa [zero_pow hsub_ne] using hinv_c.pow (Q.natDegree - k)
      simpa using hp0.const_mul (Q.coeff k)
    simp only [Finset.sum_const_zero, add_zero] at hrhs_tend
    have hev : (fun t : ℝ => ((t : ℂ))⁻¹ ^ Q.natDegree * Q.eval (t : ℂ)) =ᶠ[Filter.atTop]
        fun t : ℝ => Q.coeff Q.natDegree +
          ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * ((t : ℂ))⁻¹ ^ (Q.natDegree - k) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_add]
      have hlead : ((t : ℂ))⁻¹ ^ Q.natDegree * (Q.coeff Q.natDegree * (t : ℂ) ^ Q.natDegree) =
          Q.coeff Q.natDegree := by
        calc ((t : ℂ))⁻¹ ^ Q.natDegree * (Q.coeff Q.natDegree * (t : ℂ) ^ Q.natDegree)
            = Q.coeff Q.natDegree * (((t : ℂ))⁻¹ * (t : ℂ)) ^ Q.natDegree := by
                rw [mul_pow]
                ring
          _ = Q.coeff Q.natDegree := by rw [inv_mul_cancel₀ ht_ne, one_pow, mul_one]
      rw [hlead, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hsplit_d : Q.natDegree = (Q.natDegree - k) + k :=
        (Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hk))).symm
      calc ((t : ℂ))⁻¹ ^ Q.natDegree * (Q.coeff k * (t : ℂ) ^ k)
          = Q.coeff k * (((t : ℂ))⁻¹ ^ (Q.natDegree - k) * (((t : ℂ))⁻¹ ^ k * (t : ℂ) ^ k)) := by
              conv_lhs => rw [hsplit_d, pow_add]
              ring
        _ = Q.coeff k * ((t : ℂ))⁻¹ ^ (Q.natDegree - k) := by
              rw [← mul_pow, inv_mul_cancel₀ ht_ne, one_pow, mul_one]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
      (tendsto_nhds_unique hrhs_tend (hlhs.congr' hev))
/-- Chaudouard–Zydor isolation (Duke Math. J. 170, Thm. 1.3): `evalExpRay F t → zeroModeConst F`. -/
theorem tendsto_evalExpRay_zeroModeConst {m : ℕ} {F : ExpPolyRay m}
    (hneg : HasNegativeExponents F) (hpure : IsPureZeroConst F) :
    Filter.Tendsto (evalExpRay F) Filter.atTop (nhds (zeroModeConst F)) := by
  have hp : F.zeroPoly = Polynomial.C (zeroModeConst F) := hpure
  have hsub : Filter.Tendsto (fun t : ℝ => evalExpRay F t - zeroModeConst F)
      Filter.atTop (nhds 0) :=
    (tendsto_evalExpRay_sub_zeroPoly hneg).congr (fun t => by rw [hp, Polynomial.eval_C])
  have hadd := hsub.add (tendsto_const_nhds (x := zeroModeConst F))
  rw [zero_add] at hadd
  exact hadd.congr (fun t => sub_add_cancel (evalExpRay F t) (zeroModeConst F))
/-- Asymptotic shift-invariance `F(t + t₀) - F(t) → 0` (`t₀ > 0`) forces `IsPureZeroConst F`. -/
theorem isPureZeroConst_of_shift_tendsto_zero {m : ℕ} {F : ExpPolyRay m}
    (hneg : HasNegativeExponents F) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hshift : Filter.Tendsto (fun t : ℝ => evalExpRay F (t + t₀) - evalExpRay F t)
      Filter.atTop (nhds 0)) :
    IsPureZeroConst F ∧ Filter.Tendsto (evalExpRay F) Filter.atTop (nhds (zeroModeConst F)) := by
  have htail := tendsto_evalExpRay_sub_zeroPoly hneg
  have htail_shift :
      Filter.Tendsto (fun t : ℝ => evalExpRay F (t + t₀) - F.zeroPoly.eval ((t : ℂ) + (t₀ : ℂ)))
        Filter.atTop (nhds 0) :=
    (htail.comp (Filter.tendsto_atTop_add_const_right Filter.atTop t₀ Filter.tendsto_id)).congr
      (fun t => by simp [Function.comp, Complex.ofReal_add])
  let Q : Polynomial ℂ := shiftPoly (t₀ : ℂ) F.zeroPoly - F.zeroPoly
  have hQ_tend : Filter.Tendsto (fun t : ℝ => Q.eval (t : ℂ)) Filter.atTop (nhds 0) := by
    have hcomb := (hshift.sub htail_shift).add htail
    simp only [sub_zero, zero_add] at hcomb
    refine hcomb.congr (fun t => ?_)
    simp only [Q, Polynomial.eval_sub, eval_shiftPoly]
    ring
  have ht₀_ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht₀)
  have hQ0 : shiftPoly (t₀ : ℂ) F.zeroPoly = F.zeroPoly :=
    sub_eq_zero.mp (eq_zero_of_poly_tendsto_zero_atTop Q hQ_tend)
  have hpure : IsPureZeroConst F := eq_C_eval_zero_of_shiftPoly_eq ht₀_ne hQ0
  exact ⟨hpure, tendsto_evalExpRay_zeroModeConst hneg hpure⟩
/-- Analytic uniqueness of `zeroModeConst` for negative-exponent rays agreeing on `[T₀, ∞)`. -/
theorem zeroModeConst_unique_of_eventually_eq {m₁ m₂ : ℕ} {F₁ : ExpPolyRay m₁}
    {F₂ : ExpPolyRay m₂} (hneg₁ : HasNegativeExponents F₁) (hpure₁ : IsPureZeroConst F₁)
    (hneg₂ : HasNegativeExponents F₂) (hpure₂ : IsPureZeroConst F₂) (T₀ : ℝ)
    (heq : ∀ t : ℝ, T₀ ≤ t → evalExpRay F₁ t = evalExpRay F₂ t) :
    zeroModeConst F₁ = zeroModeConst F₂ := by
  have hev : evalExpRay F₁ =ᶠ[Filter.atTop] evalExpRay F₂ := by
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
    exact heq t ht
  exact tendsto_nhds_unique ((tendsto_evalExpRay_zeroModeConst hneg₁ hpure₁).congr' hev)
    (tendsto_evalExpRay_zeroModeConst hneg₂ hpure₂)
/-- Quantitative `O(exp(-δ * t))` convergence bound under `HasStrictSpectralGap δ F`. -/
theorem exists_exp_decay_bound_of_strictSpectralGap {m : ℕ} {F : ExpPolyRay m} {δ : ℝ}
    (hpure : IsPureZeroConst F) (hgap : HasStrictSpectralGap δ F) :
    ∃ C : ℝ, ∃ T₀ : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, T₀ ≤ t → ‖evalExpRay F t - zeroModeConst F‖ ≤ C * Real.exp (-δ * t) := by
  let G : ExpPolyRay m :=
    { zeroPoly := 0, exponent := fun i => F.exponent i + δ, coeff := F.coeff }
  have hGneg : HasNegativeExponents G := fun i => by
    change F.exponent i + δ < 0
    linarith [hgap.2 i]
  have hGpure : IsPureZeroConst G := by simp [IsPureZeroConst, zeroModeConst, G]
  have hGlim : Filter.Tendsto (evalExpRay G) Filter.atTop (nhds 0) := by
    simpa [zeroModeConst, G] using tendsto_evalExpRay_zeroModeConst hGneg hGpure
  have hnorm_lim : Filter.Tendsto (fun t : ℝ => ‖evalExpRay G t‖) Filter.atTop (nhds 0) := by
    simpa using hGlim.norm
  rcases Filter.eventually_atTop.mp (hnorm_lim.eventually (gt_mem_nhds zero_lt_one)) with ⟨T₁, hT₁⟩
  refine ⟨1, max 0 T₁, zero_le_one, fun t ht => ?_⟩
  have hlt1 : ‖evalExpRay G t‖ ≤ 1 := le_of_lt (hT₁ t ((le_max_right 0 T₁).trans ht))
  have hrel : evalExpRay F t - zeroModeConst F =
      evalExpRay G t * Complex.ofReal (Real.exp (-δ * t)) := by
    unfold evalExpRay
    rw [hpure, Polynomial.eval_C, add_sub_cancel_left]
    simp only [G, Polynomial.eval_zero, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [hrel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_right hlt1 (le_of_lt (Real.exp_pos _))
/-- Mixed exponential-polynomial expansion pairing `I^t(f')` and `J^t(f)` across ranks `(n, r)`. -/
structure MixedRtfExpansion (n r m : ℕ) where
  /-- Positive chamber direction weights on the rank-`n` linear side. -/
  linearSlope : Fin n → ℝ
  /-- Positive chamber direction weights on the Witt-rank-`r` unitary side. -/
  unitarySlope : Fin r → ℝ
  /-- Truncated linear Jacquet–Rallis exponential-polynomial ray `t ↦ I^t(f')`. -/
  linearRay : ExpPolyRay m
  /-- Truncated unitary Bessel exponential-polynomial ray `t ↦ J^t(f)`. -/
  unitaryRay : ExpPolyRay m
/-- Extensionality for `MixedRtfExpansion`. -/
@[scoped ext] theorem mixedRtfExpansion_ext {n r m : ℕ} {E₁ E₂ : MixedRtfExpansion n r m}
    (hls : E₁.linearSlope = E₂.linearSlope) (hus : E₁.unitarySlope = E₂.unitarySlope)
    (hlr : E₁.linearRay = E₂.linearRay) (hur : E₁.unitaryRay = E₂.unitaryRay) : E₁ = E₂ :=
  match E₁, E₂, hls, hus, hlr, hur with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Regularity predicate on `MixedRtfExpansion`: positive slopes, negative modes, constant `P_0`. -/
def IsRegularRtfExpansion {n r m : ℕ} (E : MixedRtfExpansion n r m) : Prop :=
  (∀ i : Fin n, 0 < E.linearSlope i) ∧ (∀ j : Fin r, 0 < E.unitarySlope j) ∧
    (HasNegativeExponents E.linearRay ∧ IsPureZeroConst E.linearRay) ∧
    (HasNegativeExponents E.unitaryRay ∧ IsPureZeroConst E.unitaryRay)
/-- Endoscopic constant-term comparison: `I^t(f') - J^t(f) → 0` implies `I(f') = J(f)`. -/
theorem zeroModeConst_eq_of_mixed_matching {n r m : ℕ} {E : MixedRtfExpansion n r m}
    (hreg : IsRegularRtfExpansion E) (hmatch : Filter.Tendsto
      (fun t : ℝ => evalExpRay E.linearRay t - evalExpRay E.unitaryRay t) Filter.atTop (nhds 0)) :
    zeroModeConst E.linearRay = zeroModeConst E.unitaryRay := by
  rcases hreg with ⟨_, _, ⟨hnegL, hpureL⟩, ⟨hnegU, hpureU⟩⟩
  have hdiff := (tendsto_evalExpRay_zeroModeConst hnegL hpureL).sub
    (tendsto_evalExpRay_zeroModeConst hnegU hpureU)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hmatch)
/-- `ℂ`-linear regularized constant-term distribution `f ↦ J(f)` bundled as `W →ₗ[ℂ] ℂ`. -/
noncomputable def regularizedDistMap {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (I₀ : W →ₗ[ℂ] ℂ) (μ : Fin m → ℝ) (A : Fin m → (W →ₗ[ℂ] ℂ)) : W →ₗ[ℂ] ℂ where
  toFun f := zeroModeConst
    { zeroPoly := Polynomial.C (I₀ f), exponent := μ, coeff := fun i => Polynomial.C (A i f) }
  map_add' f g := by simp [zeroModeConst]
  map_smul' c f := by simp [zeroModeConst]
/-- Pointwise convergence of `I^t(f)` to `regularizedDistMap I₀ μ A f = I₀ f` for `μ i < 0`. -/
theorem tendsto_truncatedDist_regularizedDistMap {m : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] (I₀ : W →ₗ[ℂ] ℂ) (μ : Fin m → ℝ) (A : Fin m → (W →ₗ[ℂ] ℂ))
    (hμ : ∀ i : Fin m, μ i < 0) (f : W) :
    regularizedDistMap I₀ μ A f = I₀ f ∧
      Filter.Tendsto (fun t : ℝ => evalExpRay
        { zeroPoly := Polynomial.C (I₀ f), exponent := μ,
          coeff := fun i => Polynomial.C (A i f) } t)
        Filter.atTop (nhds (regularizedDistMap I₀ μ A f)) := by
  refine ⟨by simp [regularizedDistMap, zeroModeConst], ?_⟩
  let F : ExpPolyRay m :=
    { zeroPoly := Polynomial.C (I₀ f), exponent := μ, coeff := fun i => Polynomial.C (A i f) }
  exact tendsto_evalExpRay_zeroModeConst (F := F) hμ (by simp [IsPureZeroConst, zeroModeConst, F])

/-! ### 4. Explicit Low-Rank Truncated Evaluations and Closed Ground Witnesses -/

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
/-- Explicit scalar rank-`1` single-wall Arthur truncation `K - 1_{T < h} • K_B`. -/
noncomputable def singleWallTruncate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T h : ℝ) (K KB : V) : V := K - (if T < h then (1 : ℝ) else 0) • KB
/-- Singleton parabolic formula `relArthurTruncate {i} = singleWallTruncate (T i) (H i) ...`. -/
theorem relArthurTruncate_singleton {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : Fin n) (T H : Fin n → ℝ) (K : Finset (Fin n) → V) :
    relArthurTruncate ({i} : Finset (Fin n)) T H K =
      singleWallTruncate (T i) (H i) (K {i}) (K ∅) := by
  unfold relArthurTruncate singleWallTruncate
  have hp : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
    ext S
    simp [Finset.subset_singleton_iff]
  rw [hp, Finset.sum_pair (Finset.empty_ne_singleton i)]
  have hsign : relArthurSign (∅ : Finset (Fin n)) {i} = -1 := by simp [relArthurSign]
  have hcone : relAcuteCone (∅ : Finset (Fin n)) {i} T H = if T i < H i then 1 else 0 := by
    simp [relAcuteCone]
  rw [hsign, hcone, relArthurSign_self, relAcuteCone_self]
  simp only [Int.cast_neg, Int.cast_one, mul_one, one_smul, neg_one_mul, neg_smul]
  abel
/-- Explicit rank-`2` (`4`-subset diamond `{∅, {0}, {1}, {0, 1}}`) formula for `\Lambda^T K`. -/
theorem arthurTruncate_fin_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Fin 2 → ℝ) (K : ParabolicKernel 2 V) :
    arthurTruncate T K =
      K.term {0, 1} - (if T 1 < K.height 1 then (1 : ℝ) else 0) • K.term {0} -
        (if T 0 < K.height 0 then (1 : ℝ) else 0) • K.term {1} +
        ((if T 0 < K.height 0 then (1 : ℝ) else 0) *
          (if T 1 < K.height 1 then (1 : ℝ) else 0)) • K.term ∅ := by
  unfold arthurTruncate relArthurTruncate
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
  rw [hp, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  have hsd0 : (Finset.univ : Finset (Fin 2)) \ ∅ = {0, 1} := by decide
  have hsd1 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hsd2 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  have hsd3 : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ := by decide
  have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hc0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have h0ne1 : (0 : Fin 2) ≠ 1 := by decide
  unfold relArthurSign relAcuteCone
  rw [hsd0, hsd1, hsd2, hsd3, hc01, hc0, hc1, Finset.card_empty]
  rw [Finset.prod_pair h0ne1, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty]
  simp only [Int.reducePow, Int.cast_one, Int.cast_neg, one_mul, mul_one, one_smul, neg_one_mul,
    neg_smul]
  abel
/-- Closed rank-`2` Jacquet–Rallis parabolic kernel ground instance over `ℂ`. -/
noncomputable def rankTwoJacquetKernel : ParabolicKernel 2 ℂ :=
  { term := fun S => (S.card : ℂ) + 2 + Complex.I * (∑ i ∈ S, ((i.val : ℂ) + 1)),
    height := ![5 / 2, 9 / 2] }
/-- Closed rank-`3` Jacquet–Rallis parabolic kernel ground instance over `ℂ`. -/
noncomputable def rankThreeJacquetKernel : ParabolicKernel 3 ℂ :=
  { term := fun S => if S = Finset.univ then 6 - Complex.I else 0, height := ![4, 7, 11] }
/-- Closed rank-`2`, Witt-rank-`2` mixed relative trace kernel ground instance. -/
noncomputable def rankTwoMixedKernel : MixedRtfKernel 2 2 ℂ where
  linearParabolic := rankTwoJacquetKernel
  unitaryParabolic :=
    ⟨fun S => (2 * S.card : ℂ) + 1 + Complex.I * (∑ i ∈ S, ((i.val : ℂ) + 3)), ![3, 6]⟩
  siegelDecay := ![1 / 3, -1 / 4]
/-- Closed rank-`3`, Witt-rank-`2` mixed relative trace kernel ground instance. -/
noncomputable def rankThreeMixedKernel : MixedRtfKernel 3 2 ℂ where
  linearParabolic := rankThreeJacquetKernel
  unitaryParabolic := ⟨fun S => if S = Finset.univ then 5 + 2 * Complex.I else 0, ![2, 8]⟩
  siegelDecay := ![1 / 2, 1 / 5, -1 / 3]
/-- Closed `2`-mode decaying Bessel exponential-polynomial ray ground instance. -/
noncomputable def besselDecayRay : ExpPolyRay 2 :=
  ⟨Polynomial.C (3 - 2 * Complex.I), ![-2, -5],
    ![Polynomial.X + Polynomial.C 2, Polynomial.C (4 + Complex.I)]⟩
/-- Closed `3`-mode decaying Jacquet–Rallis exponential-polynomial ray ground instance. -/
noncomputable def jacquetDecayRay : ExpPolyRay 3 :=
  ⟨Polynomial.C (3 - 2 * Complex.I), ![-1, -3, -6],
    ![Polynomial.X + Polynomial.C 1, Polynomial.X ^ 2 + Polynomial.C 2,
      Polynomial.C (1 - Complex.I)]⟩
/-- Closed rank-`2`, Witt-rank-`2` `MixedRtfExpansion` ground instance. -/
noncomputable def rankTwoRtfExpansion : MixedRtfExpansion 2 2 2 where
  linearSlope := ![1, 3]
  unitarySlope := ![2, 5]
  linearRay := ⟨Polynomial.C (3 - 2 * Complex.I), ![-1, -4],
    ![Polynomial.X + Polynomial.C 3, Polynomial.C (2 - Complex.I)]⟩
  unitaryRay := besselDecayRay
/-- Closed rank-`3`, Witt-rank-`2` `MixedRtfExpansion` ground instance. -/
noncomputable def rankThreeRtfExpansion : MixedRtfExpansion 3 2 3 where
  linearSlope := ![2, 4, 7]
  unitarySlope := ![3, 5]
  linearRay := jacquetDecayRay
  unitaryRay := ⟨Polynomial.C (3 - 2 * Complex.I), ![-2, -4, -7],
    ![Polynomial.C 5, Polynomial.X + Polynomial.C 1, Polynomial.C Complex.I]⟩
/-- Closed `2 × 2` Hermitian Witt involution ground matrix. -/
def splitWittTwo : Matrix (Fin 2) (Fin 2) ℂ := wittInvolution 2
/-- Closed `4 × 4` Hermitian Witt involution of Witt index `2`. -/
def splitWittFour : Matrix (Fin 4) (Fin 4) ℂ := wittInvolution 4
/-- Ground witness: `rankThreeJacquetKernel` satisfies `IsCuspidalKernel`. -/
theorem isCuspidalKernel_rankThreeJacquet : IsCuspidalKernel rankThreeJacquetKernel :=
  fun S hne => by simp [rankThreeJacquetKernel, hne]
/-- Ground witness: `rankTwoJacquetKernel` satisfies `IsDeepAcutePoint ![1, 2]`. -/
theorem isDeepAcutePoint_rankTwoJacquet : IsDeepAcutePoint ![1, 2] rankTwoJacquetKernel :=
  forall_fin_two (by norm_num [rankTwoJacquetKernel]) (by norm_num [rankTwoJacquetKernel])
/-- Closed `0`-binder ground evaluation of `arthurTruncate`, `parabolicCorank`, and `acuteCone`. -/
theorem arthurTruncate_ground_eval :
    arthurTruncate ![3, 2] rankTwoJacquetKernel = (1 : ℂ) + 2 * Complex.I ∧
      arthurTruncate ![1, 2, 3] rankThreeJacquetKernel = 6 - Complex.I ∧
      parabolicCorank 2 ({0} : Finset (Fin 2)) = 1 ∧
      acuteCone ({0} : Finset (Fin 2)) ![3, 2] rankTwoJacquetKernel.height = 1 := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [arthurTruncate_fin_two]
    have hcond0 : ¬ ((![(3 : ℝ), 2] 0) < rankTwoJacquetKernel.height 0) := by
      norm_num [rankTwoJacquetKernel]
    have hcond1 : (![(3 : ℝ), 2] 1) < rankTwoJacquetKernel.height 1 := by
      norm_num [rankTwoJacquetKernel]
    simp only [hcond0, hcond1, ↓reduceIte, one_smul, zero_smul, sub_zero, zero_mul, add_zero]
    have h0ne1 : (0 : Fin 2) ≠ 1 := by decide
    simp [rankTwoJacquetKernel, Finset.card_pair h0ne1, Finset.sum_pair h0ne1]
    ring
  · rw [arthurTruncate_of_isCuspidal ![1, 2, 3] isCuspidalKernel_rankThreeJacquet]
    simp [rankThreeJacquetKernel]
  · unfold acuteCone relAcuteCone
    have hsd : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [hsd, Finset.prod_singleton]
    norm_num [rankTwoJacquetKernel]
/-- Ground witness: `rankTwoMixedKernel` satisfies `IsContractiveSiegel`. -/
theorem isContractiveSiegel_rankTwoMixed : IsContractiveSiegel rankTwoMixedKernel :=
  ⟨forall_fin_two (by norm_num [rankTwoMixedKernel]) (by norm_num [rankTwoMixedKernel]),
    forall_fin_two (by norm_num [rankTwoMixedKernel, rankTwoJacquetKernel])
      (by norm_num [rankTwoMixedKernel, rankTwoJacquetKernel]),
    forall_fin_two (by simp [rankTwoMixedKernel]) (by simp [rankTwoMixedKernel])⟩
/-- Ground witness: `rankThreeMixedKernel` also satisfies `IsContractiveSiegel`. -/
theorem isContractiveSiegel_rankThreeMixed : IsContractiveSiegel rankThreeMixedKernel :=
  ⟨forall_fin_three (by norm_num [rankThreeMixedKernel]) (by norm_num [rankThreeMixedKernel])
      (by norm_num [rankThreeMixedKernel]),
    forall_fin_three (by simp [rankThreeMixedKernel, rankThreeJacquetKernel])
      (by simp [rankThreeMixedKernel, rankThreeJacquetKernel])
      (by simp [rankThreeMixedKernel, rankThreeJacquetKernel]),
    forall_fin_two (by simp [rankThreeMixedKernel]) (by simp [rankThreeMixedKernel])⟩
/-- Closed ground evaluation of `multiWallSiegelBound`, `mixedTruncateDefect`, and Witt `det`. -/
theorem mixedKernel_and_witt_ground_eval :
    multiWallSiegelBound rankTwoMixedKernel = 6 / 5 ∧
      multiWallSiegelBound rankThreeMixedKernel = 15 / 8 ∧
      mixedTruncateDefect ![1, 2, 3] ![0, 1] rankThreeMixedKernel = 1 - 3 * Complex.I ∧
      Matrix.det splitWittTwo + Matrix.det splitWittFour = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold multiWallSiegelBound
    rw [Fin.prod_univ_two]
    norm_num [rankTwoMixedKernel]
  · unfold multiWallSiegelBound
    rw [Fin.prod_univ_three]
    norm_num [rankThreeMixedKernel]
  · unfold mixedTruncateDefect
    dsimp only [rankThreeMixedKernel]
    have hcuspU : IsCuspidalKernel
        { term := fun S : Finset (Fin 2) => if S = Finset.univ then (5 : ℂ) + 2 * Complex.I else 0,
          height := ![2, 8] } := fun S hne => by simp [hne]
    rw [arthurTruncate_of_isCuspidal ![1, 2, 3] isCuspidalKernel_rankThreeJacquet]
    rw [arthurTruncate_of_isCuspidal ![0, 1] hcuspU]
    simp [rankThreeJacquetKernel]
    ring
  · have hdet2 : Matrix.det splitWittTwo = -1 := by
      rw [Matrix.det_fin_two]
      simp [splitWittTwo, wittInvolution]
    have hdet4 : Matrix.det splitWittFour = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [splitWittFour, wittInvolution, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
      norm_num
    rw [hdet2, hdet4]
    norm_num
/-- Closed ground evaluation of `singleWallTruncate`, Siegel shells, cones, and intervals. -/
theorem shells_and_cones_ground_eval :
    singleWallTruncate 1 3 (5 : ℝ) 2 = 3 ∧
      geometricShell 6 (1 / 2) 2 + expDecayShell 4 1 0 0 = 11 / 2 ∧
      obtuseCone ({0} : Finset (Fin 2)) ![5, 5] ![2, 3] +
        coweightCone (fun i => EuclideanSpace.single i (1 : ℝ)) ({0} : Finset (Fin 2))
          (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![2, 4]) = 2 ∧
      (parabolicInterval ({0} : Finset (Fin 2)) Finset.univ).card +
        (relArthurSign ({0, 1} : Finset (Fin 2)) {0, 1}).natAbs = 3 := by
  refine ⟨by norm_num [singleWallTruncate], by norm_num [geometricShell, expDecayShell], ?_, ?_⟩
  · rw [coweightCone_euclidean_basis]
    unfold obtuseCone relObtuseCone acuteCone relAcuteCone
    have hsd : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [hsd, Finset.prod_singleton, Finset.prod_singleton]
    norm_num
  · have hcard : (parabolicInterval ({0} : Finset (Fin 2)) Finset.univ).card = 2 := by decide
    rw [hcard, relArthurSign_self]
    norm_num
/-- Ground witness: `besselDecayRay` satisfies `HasNegativeExponents`. -/
theorem hasNegativeExponents_besselDecayRay : HasNegativeExponents besselDecayRay :=
  forall_fin_two (by simp [besselDecayRay]) (by simp [besselDecayRay])
/-- Ground witness: `besselDecayRay` has strict spectral gap `δ = 1`. -/
theorem hasStrictSpectralGap_besselDecayRay : HasStrictSpectralGap 1 besselDecayRay :=
  ⟨zero_lt_one, forall_fin_two (by simp [besselDecayRay]) (by simp [besselDecayRay])⟩
/-- Ground witness: `besselDecayRay` satisfies `IsPureZeroConst`. -/
theorem isPureZeroConst_besselDecayRay : IsPureZeroConst besselDecayRay := by
  simp [IsPureZeroConst, zeroModeConst, besselDecayRay]
/-- Ground witness: `rankTwoRtfExpansion` satisfies `IsRegularRtfExpansion`. -/
theorem isRegularRtfExpansion_rankTwo : IsRegularRtfExpansion rankTwoRtfExpansion :=
  ⟨forall_fin_two (by simp [rankTwoRtfExpansion]) (by simp [rankTwoRtfExpansion]),
    forall_fin_two (by simp [rankTwoRtfExpansion]) (by simp [rankTwoRtfExpansion]),
    ⟨forall_fin_two (by simp [rankTwoRtfExpansion]) (by simp [rankTwoRtfExpansion]),
      by simp [IsPureZeroConst, zeroModeConst, rankTwoRtfExpansion]⟩,
    ⟨hasNegativeExponents_besselDecayRay, isPureZeroConst_besselDecayRay⟩⟩
/-- Ground witness: `rankThreeRtfExpansion` satisfies `IsRegularRtfExpansion`. -/
theorem isRegularRtfExpansion_rankThree : IsRegularRtfExpansion rankThreeRtfExpansion :=
  ⟨forall_fin_three (by simp [rankThreeRtfExpansion]) (by simp [rankThreeRtfExpansion])
      (by simp [rankThreeRtfExpansion]),
    forall_fin_two (by simp [rankThreeRtfExpansion]) (by simp [rankThreeRtfExpansion]),
    ⟨forall_fin_three (by simp [rankThreeRtfExpansion, jacquetDecayRay])
        (by simp [rankThreeRtfExpansion, jacquetDecayRay])
        (by simp [rankThreeRtfExpansion, jacquetDecayRay]),
      by simp [IsPureZeroConst, zeroModeConst, rankThreeRtfExpansion, jacquetDecayRay]⟩,
    ⟨forall_fin_three (by simp [rankThreeRtfExpansion]) (by simp [rankThreeRtfExpansion])
        (by simp [rankThreeRtfExpansion]),
      by simp [IsPureZeroConst, zeroModeConst, rankThreeRtfExpansion]⟩⟩
/-- Closed ground evaluation of ray operations, `arthurTruncateLinearMap`, and distributions. -/
theorem expPolyRay_and_dist_ground_eval :
    zeroModeConst besselDecayRay = 3 - 2 * Complex.I ∧
      zeroModeConst (appendExpRay besselDecayRay jacquetDecayRay) = 6 - 4 * Complex.I ∧
      evalExpRay (shiftExpRay 0 (smulExpRay 2 rankThreeRtfExpansion.unitaryRay)) 0 +
        (rankTwoRtfExpansion.linearSlope 0 + rankThreeRtfExpansion.unitarySlope 1 : ℝ) =
        24 - 2 * Complex.I ∧
      regularizedDistMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ![-1, -2]
        ![LinearMap.id, LinearMap.id] (4 + Complex.I) +
        (shiftPoly (2 : ℂ) Polynomial.X).eval 3 +
        (arthurTruncateLinearMap (𝕜 := ℂ) ![3, 2] ![5 / 2, 9 / 2])
          rankTwoJacquetKernel.term Finset.univ = (10 : ℂ) + 3 * Complex.I := by
  refine ⟨by simp [zeroModeConst, besselDecayRay], ?_, ?_, ?_⟩
  · rw [zeroModeConst_append]
    simp [zeroModeConst, besselDecayRay, jacquetDecayRay]
    ring
  · rw [evalExpRay_shift, add_zero, evalExpRay_smul]
    unfold evalExpRay rankThreeRtfExpansion rankTwoRtfExpansion
    rw [Fin.sum_univ_three]
    simp
    ring
  · have htr : (arthurTruncateLinearMap (𝕜 := ℂ) ![3, 2] ![5 / 2, 9 / 2])
        rankTwoJacquetKernel.term Finset.univ = (1 : ℂ) + 2 * Complex.I := by
      change arthurTruncateFamily ![3, 2] rankTwoJacquetKernel.height rankTwoJacquetKernel.term
        Finset.univ = (1 : ℂ) + 2 * Complex.I
      rw [arthurTruncateFamily_univ]
      exact arthurTruncate_ground_eval.1
    rw [htr]
    simp [regularizedDistMap, zeroModeConst]
    ring

/-! ### 5. Sharpness of Truncation, Degree-Zero Invariance, and Negative Chamber Exponents -/

/-- Sharpness 1: any nonzero constant Eisenstein ray `m ↦ c` (`c ≠ 0`) fails `Summable` over `ℕ`. -/
theorem not_summable_untruncated_const {E : Type*} [NormedAddCommGroup E] {c : E} (hc : c ≠ 0) :
    ¬ Summable (fun _ : ℕ => c) :=
  fun hs => hc (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
/-- Closed ground sharpness witness: the untruncated unit ray `m ↦ (1 : ℝ)` is not summable. -/
theorem not_summable_unit_eisenstein_ray : ¬ Summable (fun _ : ℕ => (1 : ℝ)) :=
  not_summable_untruncated_const one_ne_zero
/-- Sharpness 2: over any `[CommRing K]`, `X + C c` fails shift-invariance whenever `t₀ ≠ 0`. -/
theorem shiftPoly_linear_ne_self {K : Type*} [CommRing K] (c : K) {t₀ : K} (ht₀ : t₀ ≠ 0) :
    shiftPoly t₀ (Polynomial.X + Polynomial.C c) ≠ Polynomial.X + Polynomial.C c ∧
      ∀ t : K, (Polynomial.X + Polynomial.C c).eval (t + t₀) ≠
        (Polynomial.X + Polynomial.C c).eval t := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hval := congrArg (Polynomial.eval 0) heq
    simp only [eval_shiftPoly, zero_add, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] at hval
    have hsub : (t₀ + c) - c = c - c := congrArg (· - c) hval
    have hring : (t₀ + c) - c = t₀ := by ring
    rw [hring, sub_self] at hsub
    exact ht₀ hsub
  · intro t heval
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at heval
    have hsub : (t + t₀ + c) - (t + c) = (t + c) - (t + c) := congrArg (· - (t + c)) heval
    have hring : (t + t₀ + c) - (t + c) = t₀ := by ring
    rw [hring, sub_self] at hsub
    exact ht₀ hsub
/-- Closed `2`-mode ray with positive exponent `μ_0 = 1 > 0` testing `HasNegativeExponents`. -/
noncomputable def positiveChamberRay : ExpPolyRay 2 :=
  { zeroPoly := Polynomial.C 2, exponent := ![1, -2], coeff := ![Polynomial.C 1, Polynomial.C 3] }
/-- Sharpness 3: for `μ > 0`, `exp(μ * t) → +∞`, and `positiveChamberRay` has no finite limit. -/
theorem tendsto_atTop_and_no_limit_positiveChamberRay :
    (∀ μ : ℝ, 0 < μ → Filter.Tendsto (fun t : ℝ => Real.exp (μ * t)) Filter.atTop Filter.atTop) ∧
      Filter.Tendsto (fun t : ℝ => (evalExpRay positiveChamberRay t).re)
        Filter.atTop Filter.atTop ∧
      ¬ ∃ L : ℂ, Filter.Tendsto (evalExpRay positiveChamberRay) Filter.atTop (nhds L) := by
  have hexp_pos : ∀ μ : ℝ, 0 < μ →
      Filter.Tendsto (fun t : ℝ => Real.exp (μ * t)) Filter.atTop Filter.atTop :=
    fun μ hμ => Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id)
  have hre_eq : (fun t : ℝ => (evalExpRay positiveChamberRay t).re) =
      fun t : ℝ => Real.exp t + (2 + 3 * Real.exp (-2 * t)) := by
    ext t
    unfold evalExpRay positiveChamberRay
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_C, one_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hdecay : Filter.Tendsto (fun t : ℝ => 2 + 3 * Real.exp (-2 * t)) Filter.atTop (nhds 2) := by
    have hneg2 : Filter.Tendsto (fun t : ℝ => -2 * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    have h3 := (Real.tendsto_exp_atBot.comp hneg2).const_mul 3
    rw [mul_zero] at h3
    simpa using tendsto_const_nhds.add h3
  have hre_top : Filter.Tendsto (fun t : ℝ => (evalExpRay positiveChamberRay t).re)
      Filter.atTop Filter.atTop := by
    rw [hre_eq]
    exact Filter.Tendsto.atTop_add Real.tendsto_exp_atTop hdecay
  refine ⟨hexp_pos, hre_top, ?_⟩
  rintro ⟨L, hL⟩
  have hre_conv := Complex.continuous_re.continuousAt.tendsto.comp hL
  have hev_lt := hre_conv.eventually (gt_mem_nhds (lt_add_one L.re))
  have hev_gt := hre_top.eventually_ge_atTop (L.re + 1)
  rcases (hev_lt.and hev_gt).exists with ⟨_, hlt, hge⟩
  dsimp [Function.comp] at hlt
  linarith
/-- Ground evaluation on `positiveChamberRay` ensuring positive producer coverage in the dossier. -/
theorem evalExpRay_positiveChamberRay_zero : evalExpRay positiveChamberRay 0 = 6 := by
  unfold evalExpRay positiveChamberRay
  rw [Fin.sum_univ_two]
  simp
  norm_num
/-- Sharpness 4: when `1 ≤ |r|` and `C ≠ 0`, `geometricShell C r` is not norm-summable over `ℕ`. -/
theorem not_summable_geometricShell_of_one_le_abs {C r : ℝ} (hC : C ≠ 0) (hr : 1 ≤ |r|) :
    ¬ Summable (fun m : ℕ => ‖geometricShell C r m‖) := by
  intro hs
  have hpos : 0 < |C| := abs_pos.mpr hC
  rcases Filter.eventually_atTop.mp (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hpos)) with
    ⟨m, hm⟩
  have hlt := hm m (le_refl m)
  have hge : |C| ≤ ‖geometricShell C r m‖ := by
    simp only [geometricShell, Real.norm_eq_abs, abs_mul, abs_pow]
    exact le_mul_of_one_le_right (le_of_lt hpos) (one_le_pow₀ hr)
  linarith

end NumberTheory.Automorphic.ArthurTruncateRtf
end
