module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Orientation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Oriented Line Graphs, Bracket Arrow Weights, and Balancing Conditions

Projective bracket calculus on lifted Euclidean configurations, oriented line-graph arrow weights
for weak $d$-orientations, well-founded acyclic stream path sums, the balancing matrix and
kernel balancing predicate `EuclideanGeometry.IsBalancedAt` (including its square-minor determinant
equivalence and projective coordinate-change invariance), and the complete self-stress equivalence
for weak $d$-orientations (Heaton--Winter Lemma 1 and Heaton Theorem 2).

## Main declarations

* `EuclideanGeometry.liftedVec`, `EuclideanGeometry.matrixBracket`,
  `EuclideanGeometry.matrixBracket_mulVec`, `EuclideanGeometry.matrixBracket_comp_perm`,
  `EuclideanGeometry.matrixBracket_liftedVec_ne_zero_of_affineIndependent`,
  `EuclideanGeometry.matrixBracket_liftedVec_ne_zero_of_inGeneralPosition`.
* `EuclideanGeometry.arrowTuple`, `EuclideanGeometry.arrowTuple_def`,
  `EuclideanGeometry.arrowTuple_of_cond`, `EuclideanGeometry.arrowNum`,
  `EuclideanGeometry.arrowNum_def`, `EuclideanGeometry.arrowDen`, `EuclideanGeometry.arrowDen_def`,
  `EuclideanGeometry.arrowRatio`, `EuclideanGeometry.arrowRatio_def`,
  `EuclideanGeometry.arrowRatio_mulVec`.
* `EuclideanGeometry.wellFounded_flip_streamRel`, `EuclideanGeometry.incPathSum`,
  `EuclideanGeometry.incPathSum_eq`, `EuclideanGeometry.sourcePathSum`,
  `EuclideanGeometry.balancingMatrix`, `EuclideanGeometry.balancingMatrix_def`,
  `EuclideanGeometry.balancingMatrix_apply`, `EuclideanGeometry.IsBalancedAt`,
  `EuclideanGeometry.not_isBalancedAt_bot`, `EuclideanGeometry.isBalancedAt_mulVec_iff`,
  `EuclideanGeometry.isBalancedAt_of_card_sources_lt_sinks`,
  `EuclideanGeometry.isBalancedAt_iff_forall_det_eq_zero`.
* `EuclideanGeometry.IsBalancedAt.exists_isEquilibriumStress_ne_zero`,
  `EuclideanGeometry.IsEquilibriumStress.isBalancedAt`,
  `EuclideanGeometry.IsEquilibriumStress.isBalancedAt_of_isDOrientation`,
  `EuclideanGeometry.isBalancedAt_iff_exists_isEquilibriumStress_ne_zero`.
* Witnesses: `EuclideanGeometry.isBalancedAt_topFinFourTwo`,
  `EuclideanGeometry.not_isBalancedAt_topFinThreeThree`.
-/

@[expose] public section

open scoped EuclideanGeometry Matrix

namespace EuclideanGeometry

section HomogeneousBracket
variable {V R : Type*}

/-- The homogeneous lift $P_v = (p_v, 1) \in R^{d+1}$ of a coordinate vector
$p_v \colon \mathrm{Fin}\,d \to R$. -/
def liftedVec [One R] {d : ℕ} (p : V → Fin d → R) (v : V) : Fin (d + 1) → R :=
  Fin.snoc (α := fun _ ↦ R) (p v) 1

/-- Definitional unfolding of `EuclideanGeometry.liftedVec`. -/
theorem liftedVec_def [One R] {d : ℕ} (p : V → Fin d → R) (v : V) :
    liftedVec p v = Fin.snoc (α := fun _ ↦ R) (p v) 1 := rfl

/-- First `d` coordinates of `liftedVec p v`. -/
@[simp] theorem liftedVec_castSucc [One R] {d : ℕ} (p : V → Fin d → R) (v : V) (j : Fin d) :
    liftedVec p v j.castSucc = p v j := by
  simp [liftedVec_def]

/-- Last coordinate `1` of `liftedVec p v`. -/
@[simp] theorem liftedVec_last [One R] {d : ℕ} (p : V → Fin d → R) (v : V) :
    liftedVec p v (Fin.last d) = 1 := by
  simp [liftedVec_def]

/-- Bracket determinant $[i_0 \dots i_d]_M = \det(M_{i_0} \mid \cdots \mid M_{i_d})$ with
columns given by `M ∘ idx`. -/
def matrixBracket [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (idx : Fin (d + 1) → V) : R :=
  Matrix.det (Matrix.of fun i j : Fin (d + 1) ↦ M (idx j) i)

/-- Definitional unfolding of `EuclideanGeometry.matrixBracket`. -/
theorem matrixBracket_def [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (idx : Fin (d + 1) → V) :
    matrixBracket M idx = Matrix.det (Matrix.of fun i j : Fin (d + 1) ↦ M (idx j) i) := rfl

/-- Equivariance of `matrixBracket` under a left change-of-coordinates matrix `C`. -/
theorem matrixBracket_mulVec [CommRing R] {d : ℕ} (C : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (M : V → Fin (d + 1) → R) (idx : Fin (d + 1) → V) :
    matrixBracket (fun v ↦ C.mulVec (M v)) idx = C.det * matrixBracket M idx := by
  rw [matrixBracket_def, matrixBracket_def, ← Matrix.det_mul]
  congr 1

/-- Permuting the index tuple multiplies `matrixBracket` by the sign of the permutation. -/
theorem matrixBracket_comp_perm [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (idx : Fin (d + 1) → V) (σ : Equiv.Perm (Fin (d + 1))) :
    matrixBracket M (idx ∘ σ) = Equiv.Perm.sign σ * matrixBracket M idx := by
  rw [matrixBracket_def, matrixBracket_def]
  change Matrix.det ((Matrix.of fun i j : Fin (d + 1) ↦ M (idx j) i).submatrix id σ) = _
  rw [Matrix.det_permute']

/-- `matrixBracket` vanishes whenever two slots share the same vertex. -/
theorem matrixBracket_eq_zero_of_eq [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    {idx : Fin (d + 1) → V} {i j : Fin (d + 1)} (hij : i ≠ j) (heq : idx i = idx j) :
    matrixBracket M idx = 0 :=
  Matrix.det_zero_of_column_eq hij fun k ↦ congrArg (fun v ↦ M v k) heq

/-- If `{p (idx j)}` is affinely independent in $\mathbb{R}^d$, then the lifted bracket
`[idx 0 ... idx d]` is nonzero. -/
theorem matrixBracket_liftedVec_ne_zero_of_affineIndependent {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} {idx : Fin (d + 1) → V}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) ↦ p (idx j))) :
    matrixBracket (liftedVec (fun v j ↦ p v j)) idx ≠ 0 := by
  classical
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ liftedVec (fun v k ↦ p v k) (idx j) i
  change A.det ≠ 0
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsum_last : ∑ j : Fin (d + 1), c j = 0 := by
    have h0 := congr_fun hc_mul (Fin.last d)
    simpa [A, Matrix.mulVec, dotProduct] using h0
  have hsum_vec : ∑ j : Fin (d + 1), c j • p (idx j) = 0 := by
    ext k
    have hk := congr_fun hc_mul k.castSucc
    simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hk
  have hwv : Finset.univ.weightedVSub (fun j : Fin (d + 1) ↦ p (idx j)) c = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_last 0,
      Finset.weightedVSubOfPoint_apply]
    simpa using hsum_vec
  have hc0 : c = 0 := funext fun j ↦ haff Finset.univ c hsum_last hwv j (Finset.mem_univ j)
  exact hc_ne hc0

/-- At a general-position configuration $p \colon V \to \mathbb{R}^d$, every injective
$(d + 1)$-tuple has nonzero lifted bracket. -/
theorem matrixBracket_liftedVec_ne_zero_of_inGeneralPosition {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p)
    {idx : Fin (d + 1) → V} (hinj : Function.Injective idx) :
    matrixBracket (liftedVec (fun v j ↦ p v j)) idx ≠ 0 := by
  classical
  let s : Finset V := Finset.univ.image idx
  have hcard : s.card ≤ d + 1 := (Finset.card_image_le).trans (by simp)
  have haff_s : AffineIndependent ℝ (fun x : s ↦ p x.1) := hp s hcard
  let e : Fin (d + 1) ↪ s :=
    ⟨fun j ↦ ⟨idx j, Finset.mem_image_of_mem idx (Finset.mem_univ j)⟩,
      fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
  exact matrixBracket_liftedVec_ne_zero_of_affineIndependent (haff_s.comp_embedding e)

end HomogeneousBracket

section ArrowWeights
variable {V R : Type*}

/-- Tuple `[j₁ ... j_{d-1}, x, y] : Fin (d + 1) → V` placing `(incoming a).erase b` in ascending
order on positions `0, ..., d - 2`, `x` at `d - 1`, and `y` at `d`. Equal to `fun _ ↦ x` unless
`1 ≤ d`, `(incoming a).card = d`, and `b ∈ incoming a`. -/
def arrowTuple [LinearOrder V] (d : ℕ) (incoming : V → Finset V) (a b x y : V) :
    Fin (d + 1) → V :=
  if h : 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a then
    let s := (incoming a).erase b
    have hs : s.card = d - 1 := by
      rw [Finset.card_erase_of_mem h.2.2, h.2.1]
    fun k ↦
      if hk₁ : k.1 < d - 1 then (s.orderIsoOfFin hs ⟨k.1, hk₁⟩).1
      else if k.1 = d - 1 then x
      else y
  else fun _ ↦ x

/-- Definitional unfolding of `EuclideanGeometry.arrowTuple`. -/
theorem arrowTuple_def [LinearOrder V] (d : ℕ) (incoming : V → Finset V) (a b x y : V) :
    arrowTuple d incoming a b x y =
      if h : 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a then
        let s := (incoming a).erase b
        have hs : s.card = d - 1 := by
          rw [Finset.card_erase_of_mem h.2.2, h.2.1]
        fun k ↦
          if hk₁ : k.1 < d - 1 then (s.orderIsoOfFin hs ⟨k.1, hk₁⟩).1
          else if k.1 = d - 1 then x
          else y
      else fun _ ↦ x := rfl

/-- Coordinatewise evaluation of `EuclideanGeometry.arrowTuple` when `1 ≤ d`,
`(incoming a).card = d`, and `b ∈ incoming a`. -/
theorem arrowTuple_of_cond [LinearOrder V] {d : ℕ} (hd : 1 ≤ d)
    (incoming : V → Finset V) {a b x y : V} (hcard : (incoming a).card = d)
    (hb : b ∈ incoming a) (k : Fin (d + 1)) :
    arrowTuple d incoming a b x y k =
      if hk₁ : k.1 < d - 1 then
        (((incoming a).erase b).orderIsoOfFin (by rw [Finset.card_erase_of_mem hb, hcard])
          ⟨k.1, hk₁⟩).1
      else if k.1 = d - 1 then x
      else y := by
  have hcond : 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a := ⟨hd, hcard, hb⟩
  simp only [arrowTuple, hcond, and_self, dite_true]

/-- The numerator bracket `[j₁ ... j_{d-1}, a, c]_M` of an arrow at `a` from incoming `b` to
outgoing `c`. -/
def arrowNum [LinearOrder V] [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b c : V) : R :=
  matrixBracket M (arrowTuple d incoming a b a c)

/-- Definitional unfolding of `EuclideanGeometry.arrowNum`. -/
theorem arrowNum_def [LinearOrder V] [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b c : V) :
    arrowNum M incoming a b c = matrixBracket M (arrowTuple d incoming a b a c) := rfl

/-- The denominator bracket `[j₁ ... j_{d-1}, b, a]_M` of an arrow at `a` from incoming `b`. -/
def arrowDen [LinearOrder V] [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b : V) : R :=
  matrixBracket M (arrowTuple d incoming a b b a)

/-- Definitional unfolding of `EuclideanGeometry.arrowDen`. -/
theorem arrowDen_def [LinearOrder V] [CommRing R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b : V) :
    arrowDen M incoming a b = matrixBracket M (arrowTuple d incoming a b b a) := rfl

/-- The unsigned arrow ratio `[j₁ ... j_{d-1}, a, c]_M / [j₁ ... j_{d-1}, b, a]_M`. Equal to `0`
unless `1 ≤ d`, `(incoming a).card = d`, and `b ∈ incoming a`. -/
def arrowRatio [LinearOrder V] [Field R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b c : V) : R :=
  if 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a then
    arrowNum M incoming a b c / arrowDen M incoming a b
  else 0

/-- Definitional unfolding of `EuclideanGeometry.arrowRatio`. -/
theorem arrowRatio_def [LinearOrder V] [Field R] {d : ℕ} (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b c : V) :
    arrowRatio M incoming a b c =
      if 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a then
        arrowNum M incoming a b c / arrowDen M incoming a b
      else 0 := rfl

/-- Projective coordinate-change invariance of `arrowRatio` for any matrix `C` with
`C.det ≠ 0`. -/
theorem arrowRatio_mulVec [LinearOrder V] [Field R] {d : ℕ}
    {C : Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hC : C.det ≠ 0) (M : V → Fin (d + 1) → R)
    (incoming : V → Finset V) (a b c : V) :
    arrowRatio (fun v ↦ C.mulVec (M v)) incoming a b c = arrowRatio M incoming a b c := by
  simp only [arrowRatio_def, arrowNum, arrowDen, matrixBracket_mulVec]
  split_ifs with h
  · rw [mul_div_mul_left _ _ hC]
  · rfl

private lemma arrowTuple_swap_last [LinearOrder V] {d : ℕ} (hd : 1 ≤ d)
    (incoming : V → Finset V) {a b x y : V} (hcard : (incoming a).card = d)
    (hb : b ∈ incoming a) :
    arrowTuple d incoming a b y x =
      arrowTuple d incoming a b x y ∘
        Equiv.swap ⟨d - 1, by omega⟩ (Fin.last d) := by
  ext k
  rw [arrowTuple_of_cond hd incoming hcard hb k, Function.comp_apply,
    arrowTuple_of_cond hd incoming hcard hb]
  by_cases hk₁ : k.1 < d - 1
  · have hne1 : k ≠ ⟨d - 1, by omega⟩ := fun h ↦ by simp [h] at hk₁
    have hne2 : k ≠ Fin.last d := fun h ↦ by simp [h] at hk₁; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    simp [hk₁]
  · by_cases hk₂ : k.1 = d - 1
    · have hk_eq : k = ⟨d - 1, by omega⟩ := Fin.ext hk₂
      rw [hk_eq, Equiv.swap_apply_left]
      have h1 : ¬ d < d - 1 := by omega
      have h2 : d ≠ d - 1 := by omega
      simp [h1, h2]
    · have hk_last : k = Fin.last d := Fin.ext (by simp; omega)
      rw [hk_last, Equiv.swap_apply_right]
      have h3 : ¬ d < d - 1 := by omega
      have h4 : d ≠ d - 1 := by omega
      simp [h3, h4]

private lemma matrixBracket_arrowTuple_swap [LinearOrder V] [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (M : V → Fin (d + 1) → R) (incoming : V → Finset V) {a b x y : V}
    (hcard : (incoming a).card = d) (hb : b ∈ incoming a) :
    matrixBracket M (arrowTuple d incoming a b y x) =
      - matrixBracket M (arrowTuple d incoming a b x y) := by
  rw [arrowTuple_swap_last hd incoming hcard hb, matrixBracket_comp_perm,
    Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp; omega))]
  simp

private lemma arrowTuple_injective [LinearOrder V] {d : ℕ} (hd : 1 ≤ d)
    (incoming : V → Finset V) {a b x y : V} (hcard : (incoming a).card = d)
    (hb : b ∈ incoming a) (hx : x ∉ (incoming a).erase b) (hy : y ∉ (incoming a).erase b)
    (hxy : x ≠ y) :
    Function.Injective (arrowTuple d incoming a b x y) := by
  intro i j hij
  rw [arrowTuple_of_cond hd incoming hcard hb i, arrowTuple_of_cond hd incoming hcard hb j] at hij
  have hs : ((incoming a).erase b).card = d - 1 := by rw [Finset.card_erase_of_mem hb, hcard]
  by_cases hi₁ : i.1 < d - 1 <;> by_cases hj₁ : j.1 < d - 1
  · simp only [hi₁, hj₁, ↓reduceDIte] at hij
    have heq := congrArg Fin.val ((Finset.orderIsoOfFin _ hs).injective (Subtype.ext hij))
    exact Fin.ext (by simpa using heq)
  · simp only [hi₁, hj₁, ↓reduceDIte] at hij
    have hmem : (((incoming a).erase b).orderIsoOfFin hs ⟨i.1, hi₁⟩).1 ∈
        (incoming a).erase b := (Finset.orderIsoOfFin _ hs _).2
    split_ifs at hij
    · exact (hx (hij ▸ hmem)).elim
    · exact (hy (hij ▸ hmem)).elim
  · simp only [hi₁, hj₁, ↓reduceDIte] at hij
    have hmem : (((incoming a).erase b).orderIsoOfFin hs ⟨j.1, hj₁⟩).1 ∈
        (incoming a).erase b := (Finset.orderIsoOfFin _ hs _).2
    split_ifs at hij
    · exact (hx (hij.symm ▸ hmem)).elim
    · exact (hy (hij.symm ▸ hmem)).elim
  · simp only [hi₁, hj₁, ↓reduceDIte] at hij
    by_cases hi₂ : i.1 = d - 1 <;> by_cases hj₂ : j.1 = d - 1
    · exact Fin.ext (by omega)
    · simp only [hi₂, hj₂, ↓reduceIte] at hij; exact (hxy hij).elim
    · simp only [hi₂, hj₂, ↓reduceIte] at hij; exact (hxy hij.symm).elim
    · exact Fin.ext (by omega)

end ArrowWeights

section CramerLemmas
variable {V R : Type*}

/-- Given an incoming set `incoming a` of size `d` in `H.neighborSet a` and a general-position
configuration `p`, every `b ∈ incoming a` has nonzero arrow denominator
`[j₁ ... j_{d-1}, b, a]`. -/
theorem arrowDen_liftedVec_ne_zero [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    {H : G.Subgraph} {incoming : V → Finset V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) (hd : 1 ≤ d) {a b : V}
    (hsub : (incoming a : Set V) ⊆ H.neighborSet a) (hcard : (incoming a).card = d)
    (hb : b ∈ incoming a) :
    arrowDen (liftedVec (fun v j ↦ p v j)) incoming a b ≠ 0 := by
  have hba : b ≠ a := fun h ↦ H.loopless.irrefl a (h ▸ hsub hb)
  have ha_nmem : a ∉ (incoming a).erase b := fun h ↦
    H.loopless.irrefl a (hsub (Finset.mem_of_mem_erase h))
  exact matrixBracket_liftedVec_ne_zero_of_inGeneralPosition hp
    (arrowTuple_injective hd incoming hcard hb (Finset.notMem_erase b _) ha_nmem hba)

private noncomputable def incomingEquiv [LinearOrder V] {d : ℕ} (s : Finset V) (hs : s.card = d) :
    Fin (d + 1) ≃ Option s :=
  Equiv.trans
    (show Fin (d + 1) ≃ Fin d ⊕ Unit from
      { toFun := fun i ↦ if hi : i.1 < d then Sum.inl ⟨i.1, hi⟩ else Sum.inr ()
        invFun := Sum.elim (fun i ↦ i.castSucc) (fun _ ↦ Fin.last d)
        left_inv := fun i ↦ by
          by_cases hi : i.1 < d
          · simp [hi]
          · simp [hi, Fin.ext_iff]; omega
        right_inv := fun x ↦ by rcases x with i | ⟨⟩ <;> simp })
    ((Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv (Equiv.refl Unit)).trans
      (Equiv.optionEquivSumPUnit s).symm)

private lemma incomingEquiv_last [LinearOrder V] {d : ℕ} (s : Finset V) (hs : s.card = d) :
    incomingEquiv s hs (Fin.last d) = none := by
  simp [incomingEquiv]

private lemma cramer_updateCol_eq_arrowNum [LinearOrder V] [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (M : V → Fin (d + 1) → R) (incoming : V → Finset V) {a b c : V}
    (hcard : (incoming a).card = d) (hb : b ∈ incoming a) :
    ∃ σ : Equiv.Perm (Fin (d + 1)),
      let e := incomingEquiv (incoming a) hcard
      let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
        Matrix.of fun i j ↦ M (Option.elim (e j) a (·.1)) i
      let idx₀ : Fin (d + 1) := e.symm (some ⟨b, hb⟩)
      (A.updateCol idx₀ (M c)).det = Equiv.Perm.sign σ * (-arrowNum M incoming a b c) ∧
      A.det = Equiv.Perm.sign σ * arrowDen M incoming a b := by
  classical
  let e := incomingEquiv (incoming a) hcard
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun i j ↦ M (Option.elim (e j) a (·.1)) i
  let idx₀ : Fin (d + 1) := e.symm (some ⟨b, hb⟩)
  let tBase : Fin (d + 1) → V := fun j ↦ Option.elim (e j) a (·.1)
  have hs : ((incoming a).erase b).card = d - 1 := by
    rw [Finset.card_erase_of_mem hb, hcard]
  have hbij : ∃ σ : Equiv.Perm (Fin (d + 1)), tBase ∘ σ = arrowTuple d incoming a b b a ∧
      σ ⟨d - 1, by omega⟩ = idx₀ := by
    let g : Fin (d + 1) → Option (incoming a) := fun k ↦
      if hk₁ : k.1 < d - 1 then
        let w := ((incoming a).erase b).orderIsoOfFin hs ⟨k.1, hk₁⟩
        some ⟨w.1, Finset.mem_of_mem_erase w.2⟩
      else if k.1 = d - 1 then some ⟨b, hb⟩
      else none
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_cases hi₁ : i.1 < d - 1 <;> by_cases hj₁ : j.1 < d - 1
      · simp only [g, hi₁, hj₁, ↓reduceDIte] at hij
        have heq : (((incoming a).erase b).orderIsoOfFin hs ⟨i.1, hi₁⟩).1 =
            (((incoming a).erase b).orderIsoOfFin hs ⟨j.1, hj₁⟩).1 :=
          congrArg (fun x : incoming a ↦ x.1) (Option.some.inj hij)
        exact Fin.ext (by
          simpa using congrArg Fin.val ((Finset.orderIsoOfFin _ hs).injective (Subtype.ext heq)))
      · simp only [g, hi₁, hj₁, ↓reduceDIte] at hij
        split_ifs at hij
        have hmem := (((incoming a).erase b).orderIsoOfFin hs ⟨i.1, hi₁⟩).2
        have heq : (((incoming a).erase b).orderIsoOfFin hs ⟨i.1, hi₁⟩).1 = b :=
          congrArg (fun x : incoming a ↦ x.1) (Option.some.inj hij)
        exact (Finset.notMem_erase b _ (heq ▸ hmem)).elim
      · simp only [g, hi₁, hj₁, ↓reduceDIte] at hij
        split_ifs at hij
        have hmem := (((incoming a).erase b).orderIsoOfFin hs ⟨j.1, hj₁⟩).2
        have heq : (((incoming a).erase b).orderIsoOfFin hs ⟨j.1, hj₁⟩).1 = b :=
          congrArg (fun x : incoming a ↦ x.1) (Option.some.inj hij).symm
        exact (Finset.notMem_erase b _ (heq ▸ hmem)).elim
      · simp only [g, hi₁, hj₁, ↓reduceDIte] at hij
        by_cases hi₂ : i.1 = d - 1 <;> by_cases hj₂ : j.1 = d - 1
        · exact Fin.ext (by omega)
        · simp [hi₂, hj₂] at hij
        · simp [hi₂, hj₂] at hij
        · exact Fin.ext (by omega)
    have hcard_eq : Fintype.card (Fin (d + 1)) = Fintype.card (Option (incoming a)) := by
      simp [hcard]
    let e_g : Fin (d + 1) ≃ Option (incoming a) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
    let σ : Equiv.Perm (Fin (d + 1)) := e_g.trans e.symm
    refine ⟨σ, funext fun k ↦ ?_, ?_⟩
    · change Option.elim (e (e.symm (e_g k))) a (·.1) = arrowTuple d incoming a b b a k
      rw [e.apply_symm_apply, arrowTuple_of_cond hd incoming hcard hb k]
      dsimp only [e_g, Equiv.coe_ofBijective, g]
      by_cases hk₁ : k.1 < d - 1
      · simp [hk₁]
      · by_cases hk₂ : k.1 = d - 1
        · simp [hk₂]
        · simp [hk₁, hk₂]
    · change e.symm (g ⟨d - 1, by omega⟩) = e.symm (some ⟨b, hb⟩)
      simp [g]
  obtain ⟨σ, hσ_comp, hσ_idx⟩ := hbij
  refine ⟨σ, ?_, ?_⟩
  · have hswap := matrixBracket_arrowTuple_swap hd M incoming (a := a) (b := b) (x := a) (y := c)
      hcard hb
    change matrixBracket M (arrowTuple d incoming a b c a) = -arrowNum M incoming a b c at hswap
    rw [← hswap]
    have hsub_eq : (A.updateCol idx₀ (M c)).submatrix id σ =
        Matrix.of fun i j : Fin (d + 1) ↦ M (arrowTuple d incoming a b c a j) i := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.updateCol_apply, Matrix.of_apply]
      rw [arrowTuple_of_cond hd incoming hcard hb j]
      by_cases hj : σ j = idx₀
      · have hj' : j = ⟨d - 1, by omega⟩ := σ.injective (hj.trans hσ_idx.symm)
        have hjlt : ¬ j.1 < d - 1 := by simp [hj']
        have hjv : j.1 = d - 1 := congrArg Fin.val hj'
        simp only [hj, hjlt, ite_true, dite_false]
        simp [hjv]
      · have hj' : j ≠ ⟨d - 1, by omega⟩ := fun h ↦ hj (h ▸ hσ_idx)
        have hne : j.1 ≠ d - 1 := fun h ↦ hj' (Fin.ext h)
        have hval := congr_fun hσ_comp j
        simp only [Function.comp_apply, tBase] at hval
        rw [arrowTuple_of_cond hd incoming hcard hb j] at hval
        change (if σ j = idx₀ then M c i else M ((e (σ j)).elim a (·.1)) i) = _
        simp only [hj, ite_false]
        rw [congrArg (fun v ↦ M v i) hval]
        by_cases hj₁ : j.1 < d - 1
        · simp [hj₁]
        · simp [hj₁, hne]
    have hdet := Matrix.det_permute' σ (A.updateCol idx₀ (M c))
    rw [hsub_eq] at hdet
    change matrixBracket M (arrowTuple d incoming a b c a) =
        Equiv.Perm.sign σ * (A.updateCol idx₀ (M c)).det at hdet
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hs1 <;>
      simp only [hs1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
        neg_mul] at hdet ⊢
    · exact hdet.symm
    · rw [hdet, neg_neg]
  · have hA : A.submatrix id σ =
        Matrix.of fun i j : Fin (d + 1) ↦ M (arrowTuple d incoming a b b a j) i := by
      ext i j
      exact congrArg (fun v ↦ M v i) (congr_fun hσ_comp j)
    have hdet := Matrix.det_permute' σ A
    rw [hA] at hdet
    change arrowDen M incoming a b = Equiv.Perm.sign σ * A.det at hdet
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hs1 <;>
      simp only [hs1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
        neg_mul] at hdet ⊢
    · exact hdet.symm
    · rw [hdet, neg_neg]

/-- **Cramer identity on incoming neighbors**: given `incoming a` of size `d` and nonvanishing
arrow denominators, every vector `M c` expresses uniquely via arrow ratios up to a scalar multiple
of `M a`. -/
theorem cramer_arrowRatio_add_eq_smul [LinearOrder V] [Field R] {d : ℕ} (hd : 1 ≤ d)
    (M : V → Fin (d + 1) → R) (incoming : V → Finset V) {a : V}
    (hcard : (incoming a).card = d)
    (hden : ∀ b ∈ incoming a, arrowDen M incoming a b ≠ 0) (c : V) :
    ∃ l : R,
      M c + ∑ b ∈ incoming a, arrowRatio M incoming a b c • M b = l • M a := by
  classical
  let e := incomingEquiv (incoming a) hcard
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun i j ↦ M (Option.elim (e j) a (·.1)) i
  have hAdet : A.det ≠ 0 := by
    by_cases hne : (incoming a).Nonempty
    · obtain ⟨b, hb⟩ := hne
      obtain ⟨σ, _, hA⟩ := cramer_updateCol_eq_arrowNum hd M incoming hcard hb (c := a)
      rw [hA]
      exact mul_ne_zero (by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) (hden b hb)
    · have : d = 0 := by rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hcram := Matrix.mulVec_cramer A (M c)
  have hdiv := congrArg (fun v ↦ A.det⁻¹ • v) hcram
  rw [← Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hAdet, one_smul] at hdiv
  let sol := A.det⁻¹ • Matrix.cramer A (M c)
  refine ⟨sol (Fin.last d), ?_⟩
  ext i
  have hi := congr_fun hdiv i
  change (∑ j : Fin (d + 1), M (Option.elim (e j) a (·.1)) i * sol j) = M c i at hi
  rw [← Equiv.sum_comp e.symm] at hi
  simp only [Equiv.apply_symm_apply] at hi
  rw [Fintype.sum_option] at hi
  have he_last : e.symm none = Fin.last d := by
    rw [← incomingEquiv_last (incoming a) hcard, e.symm_apply_apply]
  simp only [Option.elim, he_last] at hi
  have hsol_b : ∀ b (hb : b ∈ incoming a),
      sol (e.symm (some ⟨b, hb⟩)) = - arrowRatio M incoming a b c := by
    intro b hb
    obtain ⟨σ, hnum, hA⟩ := cramer_updateCol_eq_arrowNum hd M incoming hcard hb (c := c)
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [sol, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
    have hcond : 1 ≤ d ∧ (incoming a).card = d ∧ b ∈ incoming a := ⟨hd, hcard, hb⟩
    rw [hnum, hA, arrowRatio_def]
    simp only [hcond, and_self, ite_true]
    field_simp [hsign, hden b hb]
  have hsum_in : (∑ b ∈ incoming a, arrowRatio M incoming a b c • M b) i =
      - ∑ b : incoming a, M b.1 i * sol (e.symm (some b)) := by
    rw [Finset.sum_apply, ← Finset.sum_coe_sort (incoming a), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, hsol_b b.1 b.2]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_in]
  rw [← hi]
  ring

/-- Converse Cramer identity: if `M` coefficients satisfy homogeneous equilibrium at vertex `a`
with nonvanishing arrow denominators, then each incoming coefficient equals the outgoing
`arrowRatio`-weighted sum. -/
theorem coeff_eq_sum_arrowRatio_of_sum_eq_zero [LinearOrder V] [Field R] {d : ℕ} (hd : 1 ≤ d)
    (M : V → Fin (d + 1) → R) (incoming : V → Finset V)
    {a : V} (hcard : (incoming a).card = d)
    (hden : ∀ b ∈ incoming a, arrowDen M incoming a b ≠ 0)
    (ω : V → R) (l : R) (hout : Finset V)
    (hsum : ∑ b ∈ incoming a, ω b • M b + ∑ c ∈ hout, ω c • M c = l • M a)
    {b : V} (hb : b ∈ incoming a) :
    ω b = ∑ c ∈ hout, arrowRatio M incoming a b c * ω c := by
  classical
  choose lc hlc using fun c ↦ cramer_arrowRatio_add_eq_smul hd M incoming hcard hden c
  let rhs_b : V → R := fun v ↦ ∑ c ∈ hout, arrowRatio M incoming a v c * ω c
  have hMc : ∀ c,
      M c = lc c • M a - ∑ v ∈ incoming a, arrowRatio M incoming a v c • M v :=
    fun c ↦ eq_sub_of_add_eq (hlc c)
  have hdiff : ∑ v ∈ incoming a, (ω v - rhs_b v) • M v +
      (∑ c ∈ hout, ω c * lc c - l) • M a = 0 := by
    have h2 : ∑ c ∈ hout, ω c • M c =
        (∑ c ∈ hout, ω c * lc c) • M a - ∑ v ∈ incoming a, rhs_b v • M v := by
      calc ∑ c ∈ hout, ω c • M c
          = ∑ c ∈ hout,
              ω c • (lc c • M a - ∑ v ∈ incoming a, arrowRatio M incoming a v c • M v) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [hMc c]
        _ = ∑ c ∈ hout, (ω c * lc c) • M a -
              ∑ c ∈ hout,
                ∑ v ∈ incoming a, (arrowRatio M incoming a v c * ω c) • M v := by
            simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
            congr 1; exact Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm]
        _ = (∑ c ∈ hout, ω c * lc c) • M a - ∑ v ∈ incoming a, rhs_b v • M v := by
            rw [← Finset.sum_smul, Finset.sum_comm]
            simp only [rhs_b, Finset.sum_smul]
    rw [h2] at hsum
    ext i
    have hsum_i := congr_fun hsum i
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hsum_i ⊢
    rw [← hsum_i]
    ring
  let e := incomingEquiv (incoming a) hcard
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun i j ↦ M (Option.elim (e j) a (·.1)) i
  have hAdet : A.det ≠ 0 := by
    obtain ⟨σ, _, hA⟩ := cramer_updateCol_eq_arrowNum hd M incoming hcard hb (c := a)
    rw [hA]
    exact mul_ne_zero (by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) (hden b hb)
  let u : Fin (d + 1) → R := fun j ↦
    Option.elim (e j) (∑ c ∈ hout, ω c * lc c - l) (fun v ↦ ω v.1 - rhs_b v.1)
  have hu : A.mulVec u = 0 := by
    ext i
    change ∑ j : Fin (d + 1), M (Option.elim (e j) a (·.1)) i * u j = 0
    rw [← Equiv.sum_comp e.symm]
    simp only [u, Equiv.apply_symm_apply, Fintype.sum_option, Option.elim]
    have hdiff_i := congr_fun hdiff i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hdiff_i
    rw [← Finset.sum_coe_sort (incoming a)] at hdiff_i
    have hcomm : ∑ v : incoming a, M v.1 i * (ω v.1 - rhs_b v.1) =
        ∑ v : incoming a, (ω v.1 - rhs_b v.1) * M v.1 i :=
      Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
    rw [hcomm, ← hdiff_i]
    ring
  have hu0 : u = 0 := by
    by_contra hne
    apply hAdet
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨u, hne, hu⟩
  have hvb := congr_fun hu0 (e.symm (some ⟨b, hb⟩))
  simp only [u, Equiv.apply_symm_apply, Option.elim, Pi.zero_apply] at hvb
  exact sub_eq_zero.mp hvb

end CramerLemmas

section BalancingMatrixDefs
variable {V R : Type*}

/-- On a finite vertex type, acyclicity of `streamRel H incoming` makes its reversed relation
`fun c a ↦ streamRel H incoming a c` well-founded. -/
theorem wellFounded_flip_streamRel [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {incoming : V → Finset V} (hacyc : ∀ v, ¬ Relation.TransGen (G.streamRel H incoming) v v) :
    WellFounded (fun c a ↦ G.streamRel H incoming a c) := by
  let r : V → V → Prop := fun c a ↦ G.streamRel H incoming a c
  have hrev : ∀ x y : V,
      Relation.TransGen r x y → Relation.TransGen (G.streamRel H incoming) y x :=
    fun x y h ↦ by
      induction h with
      | single hxy => exact Relation.TransGen.single hxy
      | tail _ hbc ih => exact Relation.TransGen.head hbc ih
  have : IsTrans V (Relation.TransGen r) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen r) := ⟨fun v hv ↦ hacyc v (hrev v v hv)⟩
  have hwf : WellFounded (Relation.TransGen r) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen r)
  exact Subrelation.wf (fun {x y} (h : r x y) ↦ Relation.TransGen.single h) hwf

/-- Sum of oriented line-graph path weights ending at sink `ν`, starting from an incoming edge
`(a, b)` of `H` (traversed out of `a`). Equal to `0` if `streamRel H incoming` has a cycle. -/
noncomputable def incPathSum [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V)
    (a b : V) (ν : Sym2 V) : R := by
  classical
  exact if hacyc : ∀ v, ¬ Relation.TransGen (G.streamRel H incoming) v v then
    (wellFounded_flip_streamRel hacyc).fix (C := fun _ ↦ V → R) (fun x rec b' ↦
      if H.Adj x b' ∧ b' ∈ incoming x then
        ∑ c ∈ (Finset.univ.filter (fun c ↦ H.Adj x c ∧ c ∉ incoming x)).attach,
          have hcx : H.Adj x c.1 ∧ c.1 ∉ incoming x := (Finset.mem_filter.mp c.2).2
          arrowRatio M incoming x b' c.1 *
            if hc : x ∈ incoming c.1 then
              rec c.1 ⟨hcx.1, hcx.2, hc⟩ x
            else if s(x, c.1) = ν then 1 else 0
      else 0) a b
  else 0

/-- Unfolding equation for `EuclideanGeometry.incPathSum` when `H` is stream-acyclic and
`H.Adj a b`, `b ∈ incoming a`. -/
theorem incPathSum_eq [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (H : G.Subgraph) [DecidableRel H.Adj] (incoming : V → Finset V)
    (hacyc : ∀ v, ¬ Relation.TransGen (G.streamRel H incoming) v v)
    {a b : V} (hadj : H.Adj a b) (hb : b ∈ incoming a) (ν : Sym2 V) :
    incPathSum M H incoming a b ν =
      ∑ c ∈ Finset.univ.filter (fun c ↦ H.Adj a c ∧ c ∉ incoming a),
        arrowRatio M incoming a b c *
          if a ∈ incoming c then incPathSum M H incoming c a ν
          else if s(a, c) = ν then 1 else 0 := by
  unfold incPathSum
  rw [dite_eq_left_of_eq_true (eq_true hacyc), WellFounded.fix_eq]
  split_ifs with hxy
  · refine Finset.sum_bij (fun c _ ↦ c.1)
      (fun c _ ↦ Finset.mem_filter.mpr (by simpa only [Finset.mem_filter] using c.2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ ⟨⟨c, by simpa only [Finset.mem_filter] using hc⟩,
        Finset.mem_attach _ _, rfl⟩)
      fun c _ ↦ ?_
    congr 1
  · exact (hxy ⟨hadj, hb⟩).elim

/-- Projective coordinate-change invariance of `incPathSum` for `C.det ≠ 0`. -/
theorem incPathSum_mulVec [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    {C : Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hC : C.det ≠ 0) (M : V → Fin (d + 1) → R)
    (H : G.Subgraph) (incoming : V → Finset V) (a b : V) (ν : Sym2 V) :
    incPathSum (fun v ↦ C.mulVec (M v)) H incoming a b ν = incPathSum M H incoming a b ν := by
  classical
  by_cases hacyc : ∀ v, ¬ Relation.TransGen (G.streamRel H incoming) v v
  · have hall : ∀ x, ∀ b',
        incPathSum (fun v ↦ C.mulVec (M v)) H incoming x b' ν =
          incPathSum M H incoming x b' ν := fun x ↦ by
      refine (wellFounded_flip_streamRel hacyc).induction
        (C := fun y ↦ ∀ z,
          incPathSum (fun v ↦ C.mulVec (M v)) H incoming y z ν = incPathSum M H incoming y z ν)
        x fun y ih z ↦ ?_
      by_cases hy : H.Adj y z ∧ z ∈ incoming y
      · rw [incPathSum_eq _ H incoming hacyc hy.1 hy.2,
          incPathSum_eq _ H incoming hacyc hy.1 hy.2]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [arrowRatio_mulVec hC]
        congr 1
        split_ifs with hcy
        · exact ih c ⟨(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2, hcy⟩ y
        · rfl
        · rfl
      · unfold incPathSum
        rw [dite_eq_left_of_eq_true (eq_true hacyc), dite_eq_left_of_eq_true (eq_true hacyc)]
        rw [WellFounded.fix_eq, WellFounded.fix_eq]
        simp [hy]
    exact hall a b
  · simp [incPathSum, hacyc]

/-- Total weighted path sum $Q_{\mu, \nu}|_M$ from a source $\mu = \{u, v\}$ ($u < v$) to a sink
$\nu$ in the $\Gamma$-oriented line graph: difference between outgoing path sums at $u$ and $v$. -/
noncomputable def sourcePathSum [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V)
    (μ ν : Sym2 V) : R :=
  Sym2.lift ⟨fun u v ↦
      if u < v then incPathSum M H incoming u v ν - incPathSum M H incoming v u ν
      else if v < u then incPathSum M H incoming v u ν - incPathSum M H incoming u v ν
      else 0,
    fun u v ↦ by
      dsimp only
      by_cases h1 : u < v
      · have h2 : ¬ v < u := lt_asymm h1
        simp [h1, h2]
      · by_cases h2 : v < u
        · simp [h1, h2]
        · simp [h1, h2]⟩ μ

/-- Unfolding formula for `sourcePathSum` on `s(u, v)` with `u < v`. -/
@[simp] theorem sourcePathSum_mk_of_lt [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V}
    {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V)
    {u v : V} (huv : u < v) (ν : Sym2 V) :
    sourcePathSum M H incoming s(u, v) ν =
      incPathSum M H incoming u v ν - incPathSum M H incoming v u ν := by
  simp [sourcePathSum, huv]

/-- Projective coordinate-change invariance of `sourcePathSum` for `C.det ≠ 0`. -/
theorem sourcePathSum_mulVec [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    {C : Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hC : C.det ≠ 0) (M : V → Fin (d + 1) → R)
    (H : G.Subgraph) (incoming : V → Finset V) (μ ν : Sym2 V) :
    sourcePathSum (fun v ↦ C.mulVec (M v)) H incoming μ ν =
      sourcePathSum M H incoming μ ν := by
  induction μ using Sym2.inductionOn with | _ u v =>
  simp only [sourcePathSum, Sym2.lift_mk, incPathSum_mulVec hC]

/-- The balancing matrix $(Q_{\mu, \nu}|_M)$ indexed by sources and sinks of `(H, incoming)`. -/
noncomputable def balancingMatrix [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V}
    {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V) :
    Matrix (G.orientationSources H incoming) (G.orientationSinks H incoming) R :=
  Matrix.of fun μ ν ↦ sourcePathSum M H incoming μ.1 ν.1

/-- Definitional unfolding of `EuclideanGeometry.balancingMatrix`. -/
theorem balancingMatrix_def [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V}
    {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V) :
    balancingMatrix M H incoming =
      Matrix.of fun μ ν ↦ sourcePathSum M H incoming μ.1 ν.1 := rfl

/-- Entry evaluation of `EuclideanGeometry.balancingMatrix`. -/
@[simp, grind =] theorem balancingMatrix_apply [Fintype V] [LinearOrder V] [Field R]
    {G : SimpleGraph V} {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph)
    (incoming : V → Finset V) (μ : G.orientationSources H incoming)
    (ν : G.orientationSinks H incoming) :
    balancingMatrix M H incoming μ ν = sourcePathSum M H incoming μ.1 ν.1 := rfl

/-- Projective coordinate-change invariance of `balancingMatrix` for `C.det ≠ 0`. -/
theorem balancingMatrix_mulVec [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    {C : Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hC : C.det ≠ 0) (M : V → Fin (d + 1) → R)
    (H : G.Subgraph) (incoming : V → Finset V) :
    balancingMatrix (fun v ↦ C.mulVec (M v)) H incoming = balancingMatrix M H incoming := by
  ext μ ν
  exact sourcePathSum_mulVec hC M H incoming μ.1 ν.1

/-- `(G, H, incoming)` is balanced at `M` if there exists at least one sink and a nonzero sink
weight vector `w` in the right kernel of `balancingMatrix M H incoming`. -/
def IsBalancedAt [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V) : Prop :=
  Nonempty (G.orientationSinks H incoming) ∧
    ∃ w : G.orientationSinks H incoming → R,
      w ≠ 0 ∧ (balancingMatrix M H incoming).mulVec w = 0

/-- Definitional unfolding of `EuclideanGeometry.IsBalancedAt`. -/
theorem isBalancedAt_def [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V) :
    IsBalancedAt M H incoming =
      (Nonempty (G.orientationSinks H incoming) ∧
        ∃ w : G.orientationSinks H incoming → R,
          w ≠ 0 ∧ (balancingMatrix M H incoming).mulVec w = 0) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsBalancedAt`. -/
theorem isBalancedAt_iff [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V}
    {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V) :
    IsBalancedAt M H incoming ↔
      Nonempty (G.orientationSinks H incoming) ∧
        ∃ w : G.orientationSinks H incoming → R,
          w ≠ 0 ∧ (balancingMatrix M H incoming).mulVec w = 0 := Iff.rfl

/-- An all-desert (`⊥`) orientation has no sinks and is therefore never balanced. -/
theorem not_isBalancedAt_bot [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    (M : V → Fin (d + 1) → R) (incoming : V → Finset V) :
    ¬ IsBalancedAt M (⊥ : G.Subgraph) incoming := by
  rintro ⟨⟨⟨e, he⟩⟩, _⟩
  rw [SimpleGraph.mem_orientationSinks] at he
  have hmem := he.1
  rw [SimpleGraph.Subgraph.edgeSet_bot] at hmem
  exact hmem

/-- Balancedness is invariant under invertible projective coordinate change `C.det ≠ 0`. -/
theorem isBalancedAt_mulVec_iff [Fintype V] [LinearOrder V] [Field R] {G : SimpleGraph V} {d : ℕ}
    {C : Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hC : C.det ≠ 0) (M : V → Fin (d + 1) → R)
    (H : G.Subgraph) (incoming : V → Finset V) :
    IsBalancedAt (fun v ↦ C.mulVec (M v)) H incoming ↔ IsBalancedAt M H incoming := by
  rw [isBalancedAt_def, isBalancedAt_def, balancingMatrix_mulVec hC]

/-- Whenever `H` has strictly more sinks than sources, any assignment is automatically balanced. -/
theorem isBalancedAt_of_card_sources_lt_sinks [Fintype V] [LinearOrder V] [Field R]
    {G : SimpleGraph V} {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph)
    (incoming : V → Finset V)
    (hlt : (G.orientationSources H incoming).card < (G.orientationSinks H incoming).card) :
    IsBalancedAt M H incoming := by
  classical
  have hsinks : (G.orientationSinks H incoming).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨⟨hsinks.choose, hsinks.choose_spec⟩, ?_⟩
  let f : (G.orientationSinks H incoming → R) →ₗ[R] (G.orientationSources H incoming → R) :=
    (balancingMatrix M H incoming).mulVecLin
  have hfin : Module.finrank R (G.orientationSources H incoming → R) <
      Module.finrank R (G.orientationSinks H incoming → R) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact hlt
  have hninj : ¬ Function.Injective f := fun hinj ↦ by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨w, hw, hw_ne⟩ := hninj
  exact ⟨w, hw_ne, hw⟩

/-- **Square-minor determinant criterion**: for any `(H, incoming)` with at least one sink,
`IsBalancedAt M H incoming` holds if and only if every `(s × s)` row-selection minor of
`balancingMatrix M H incoming` has determinant zero (where `s` is the number of sinks). -/
theorem isBalancedAt_iff_forall_det_eq_zero [Fintype V] [LinearOrder V] [Field R]
    {G : SimpleGraph V} {d : ℕ} (M : V → Fin (d + 1) → R) (H : G.Subgraph)
    (incoming : V → Finset V) (hne : Nonempty (G.orientationSinks H incoming)) :
    IsBalancedAt M H incoming ↔
      ∀ μ : G.orientationSinks H incoming → G.orientationSources H incoming,
        ((balancingMatrix M H incoming).submatrix μ id).det = 0 := by
  classical
  refine ⟨fun ⟨_, w, hw_ne, hw⟩ μ ↦ ?_, fun hdet ↦ ⟨hne, ?_⟩⟩
  · refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, ?_⟩
    ext j
    simpa [Matrix.mulVec, Matrix.submatrix_apply, dotProduct] using congr_fun hw (μ j)
  · by_contra hno
    push Not at hno
    let Q := balancingMatrix M H incoming
    have hinj : Function.Injective Q.mulVecLin :=
      (injective_iff_map_eq_zero Q.mulVecLin).mpr fun w hw ↦ by
        by_contra hw_ne
        exact hno w hw_ne hw
    have hsurj : Function.Surjective Q.mulVecLin.dualMap :=
      LinearMap.dualMap_surjective_iff.mpr hinj
    have hspan : Submodule.span R (Set.range (fun i : G.orientationSources H incoming ↦ Q i)) =
        ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      let φ : (G.orientationSinks H incoming → R) →ₗ[R] R :=
        { toFun := fun w ↦ ∑ j, v j * w j
          map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by simp [mul_left_comm, Finset.mul_sum] }
      obtain ⟨ψ, hψ⟩ := hsurj φ
      have hv : v = ∑ i : G.orientationSources H incoming, ψ (Pi.single i 1) • Q i := by
        ext j
        have h1 : ψ (Q.mulVec (Pi.single j 1)) = v j := by
          simpa [φ, Pi.single_apply] using LinearMap.congr_fun hψ (Pi.single j 1)
        have hcol : Q.mulVec (Pi.single j 1) =
            ∑ i : G.orientationSources H incoming, Q i j • Pi.single i 1 := by
          ext i
          simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
        rw [hcol, map_sum] at h1
        simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] at h1 ⊢
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨κ, a, ha_inj, hsp, hli⟩ :=
      exists_linearIndependent' R (fun i : G.orientationSources H incoming ↦ Q i)
    have : Finite κ := Finite.of_injective a ha_inj
    let _ : Fintype κ := Fintype.ofFinite κ
    let B := Module.Basis.mk hli (by rw [hsp, hspan])
    have hcard_eq : Fintype.card κ = Fintype.card (G.orientationSinks H incoming) := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_fintype_fun_eq_card] at h1
      exact h1.symm
    let e := (Fintype.equivOfCardEq hcard_eq).symm
    let μ : G.orientationSinks H incoming → G.orientationSources H incoming := a ∘ e
    have hli_μ : LinearIndependent R (fun j ↦ (Q.submatrix μ id) j) :=
      hli.comp e e.injective
    have hzero_det : (Q.submatrix μ id).det = 0 := hdet μ
    rw [← Matrix.det_transpose] at hzero_det
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero_det
    apply hc_ne
    refine funext (Fintype.linearIndependent_iff.mp hli_μ c ?_)
    ext k
    have hk := congr_fun hc_mul k
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hk ⊢
    simp_rw [mul_comm (c _) _]
    exact hk

end BalancingMatrixDefs

section BalancingStressEquivalence
variable {V : Type*}

private noncomputable def evalLifted [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → ℝ) (a b : V) : ℝ := by
  classical
  exact if h : H.Adj a b then
    if h1 : b ∈ incoming a then
      ∑ ν : G.orientationSinks H incoming,
        incPathSum (liftedVec (fun v j ↦ p v j)) H incoming a b ν.1 * w ν
    else if h2 : a ∈ incoming b then
      ∑ ν : G.orientationSinks H incoming,
        incPathSum (liftedVec (fun v j ↦ p v j)) H incoming b a ν.1 * w ν
    else
      have hs : G.IsOrientationSink H incoming s(a, b) :=
        SimpleGraph.isOrientationSink_mk.mpr ⟨h, h1, h2⟩
      w ⟨s(a, b), SimpleGraph.mem_orientationSinks.mpr hs⟩
  else 0

private lemma evalLifted_of_not_adj [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → ℝ) {a b : V} (h : ¬ H.Adj a b) :
    evalLifted p H incoming w a b = 0 := by
  classical
  simp [evalLifted, h]

private lemma evalLifted_of_mem [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → ℝ) {a b : V} (hadj : H.Adj a b)
    (h1 : b ∈ incoming a) :
    evalLifted p H incoming w a b =
      ∑ ν : G.orientationSinks H incoming,
        incPathSum (liftedVec (fun v j ↦ p v j)) H incoming a b ν.1 * w ν := by
  simp [evalLifted, hadj, h1]

private lemma evalLifted_of_notMem_of_mem [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → ℝ) {a b : V} (hadj : H.Adj a b)
    (h1 : b ∉ incoming a) (h2 : a ∈ incoming b) :
    evalLifted p H incoming w a b =
      ∑ ν : G.orientationSinks H incoming,
        incPathSum (liftedVec (fun v j ↦ p v j)) H incoming b a ν.1 * w ν := by
  simp [evalLifted, hadj, h1, h2]

private lemma evalLifted_of_sink [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → ℝ) {a b : V} (hadj : H.Adj a b)
    (h1 : b ∉ incoming a) (h2 : a ∉ incoming b) :
    evalLifted p H incoming w a b =
      w ⟨s(a, b), SimpleGraph.mem_orientationSinks.mpr
        (SimpleGraph.isOrientationSink_mk.mpr ⟨hadj, h1, h2⟩)⟩ := by
  simp [evalLifted, hadj, h1, h2]

private lemma sum_sourcePathSum_sub_eq [Fintype V] [LinearOrder V] {G : SimpleGraph V} {d : ℕ}
    {R : Type*} [Field R] (M : V → Fin (d + 1) → R) (H : G.Subgraph) (incoming : V → Finset V)
    (w : G.orientationSinks H incoming → R) {a b : V} (hlt : a < b) :
    ∑ ν : G.orientationSinks H incoming, sourcePathSum M H incoming s(a, b) ν.1 * w ν =
      (∑ ν, incPathSum M H incoming a b ν.1 * w ν) -
        ∑ ν, incPathSum M H incoming b a ν.1 * w ν := by
  simp_rw [sourcePathSum_mk_of_lt M H incoming hlt, sub_mul, Finset.sum_sub_distrib]

private lemma evalLifted_symm [Fintype V] [LinearOrder V] {d : ℕ} {G : SimpleGraph V}
    (H : G.Subgraph) (incoming : V → Finset V) (p : V → EuclideanSpace ℝ (Fin d))
    {w : G.orientationSinks H incoming → ℝ}
    (hw_ker : balancingMatrix (liftedVec (fun v j ↦ p v j)) H incoming *ᵥ w = 0)
    (a b : V) :
    evalLifted p H incoming w a b = evalLifted p H incoming w b a := by
  by_cases hadj : H.Adj a b
  · have hba : H.Adj b a := hadj.symm
    by_cases h1 : b ∈ incoming a <;> by_cases h2 : a ∈ incoming b
    · rw [evalLifted_of_mem p H incoming w hadj h1, evalLifted_of_mem p H incoming w hba h2]
      let μ : G.orientationSources H incoming :=
        ⟨s(a, b), SimpleGraph.mem_orientationSources.mpr
          (SimpleGraph.isOrientationSource_mk.mpr ⟨hadj, h1, h2⟩)⟩
      have hrow := congr_fun hw_ker μ
      simp only [balancingMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at hrow
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · change ∑ ν : G.orientationSinks H incoming,
            sourcePathSum (liftedVec (fun v j ↦ p v j)) H incoming s(a, b) ν.1 * w ν = 0 at hrow
        rw [sum_sourcePathSum_sub_eq _ H incoming w hlt, sub_eq_zero] at hrow
        exact hrow
      · exact (H.loopless.irrefl a hadj).elim
      · have hrow' : ∑ ν : G.orientationSinks H incoming,
            sourcePathSum (liftedVec (fun v j ↦ p v j)) H incoming s(b, a) ν.1 * w ν = 0 := by
          simpa [μ, Sym2.eq_swap] using hrow
        rw [sum_sourcePathSum_sub_eq _ H incoming w hgt, sub_eq_zero] at hrow'
        exact hrow'.symm
    · rw [evalLifted_of_mem p H incoming w hadj h1,
        evalLifted_of_notMem_of_mem p H incoming w hba h2 h1]
    · rw [evalLifted_of_notMem_of_mem p H incoming w hadj h1 h2,
        evalLifted_of_mem p H incoming w hba h2]
    · rw [evalLifted_of_sink p H incoming w hadj h1 h2,
        evalLifted_of_sink p H incoming w hba h2 h1]
      exact congrArg w (Subtype.ext Sym2.eq_swap)
  · rw [evalLifted_of_not_adj p H incoming w hadj,
      evalLifted_of_not_adj p H incoming w fun h ↦ hadj h.symm]

private lemma evalLifted_rec [Fintype V] [LinearOrder V] {d : ℕ} {G : SimpleGraph V}
    {H : G.Subgraph} {incoming : V → Finset V}
    (hacyc : ∀ v : V, ¬ Relation.TransGen (SimpleGraph.streamRel H incoming) v v)
    (p : V → EuclideanSpace ℝ (Fin d)) (w : G.orientationSinks H incoming → ℝ)
    {a b : V} (hadj : H.Adj a b) (hb : b ∈ incoming a)
    [DecidablePred (fun c ↦ H.Adj a c ∧ c ∉ incoming a)] :
    evalLifted p H incoming w a b =
      ∑ c ∈ Finset.univ.filter (fun c ↦ H.Adj a c ∧ c ∉ incoming a),
        arrowRatio (liftedVec (fun v j ↦ p v j)) incoming a b c *
          evalLifted p H incoming w a c := by
  classical
  let M : V → Fin (d + 1) → ℝ := liftedVec (fun v j ↦ p v j)
  rw [evalLifted_of_mem p H incoming w hadj hb]
  change ∑ ν : G.orientationSinks H incoming, incPathSum M H incoming a b ν.1 * w ν = _
  rw [Finset.sum_congr rfl fun ν _ ↦ by
    rw [incPathSum_eq M H incoming hacyc hadj hb ν.1, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by convert rfl) fun c hc ↦ ?_
  have hcx := (Finset.mem_filter.mp hc).2
  rw [Finset.sum_congr rfl fun ν _ ↦ mul_assoc _ _ _, ← Finset.mul_sum]
  congr 1
  by_cases hca : a ∈ incoming c
  · rw [evalLifted_of_notMem_of_mem p H incoming w hcx.1 hcx.2 hca]
    simp [hca]; rfl
  · rw [evalLifted_of_sink p H incoming w hcx.1 hcx.2 hca]
    simp only [hca, ite_false]
    let νc : G.orientationSinks H incoming :=
      ⟨s(a, c), SimpleGraph.mem_orientationSinks.mpr
        (SimpleGraph.isOrientationSink_mk.mpr ⟨hcx.1, hcx.2, hca⟩)⟩
    rw [Finset.sum_eq_single νc]
    · simp [νc]
    · intro ν _ hne
      have hne' : s(a, c) ≠ ν.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Weak-orientation balancing to equilibrium stress**: if a weak $d$-orientation
`(H, incoming)` on `G` with at least one sink is balanced at an affinely independent
(general-position) configuration `p`, then `(G, p)` admits a nonzero equilibrium stress supported
on `H`. -/
theorem IsBalancedAt.exists_isEquilibriumStress_ne_zero [Fintype V] [LinearOrder V]
    {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    (hΓ : G.IsWeakDOrientation d H incoming) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p)
    (hbal : IsBalancedAt (liftedVec (fun v j ↦ p v j)) H incoming) :
    ∃ ω : V → V → ℝ,
      IsEquilibriumStress G p ω ∧ ω ≠ 0 ∧ ∀ u v : V, ¬ H.Adj u v → ω u v = 0 := by
  classical
  obtain ⟨_, w, hw_ne, hw_ker⟩ := hbal
  let M : V → Fin (d + 1) → ℝ := liftedVec (fun v j ↦ p v j)
  let ω : V → V → ℝ := evalLifted p H incoming w
  have hsymm : ∀ a b : V, ω a b = ω b a := evalLifted_symm H incoming p hw_ker
  have hzero : ∀ u v : V, ¬ H.Adj u v → ω u v = 0 := fun u v h ↦
    evalLifted_of_not_adj p H incoming w h
  have hω_ne : ω ≠ 0 := by
    have ⟨ν₀, hν₀⟩ : ∃ ν₀, w ν₀ ≠ 0 := by
      by_contra! hall; exact hw_ne (funext hall)
    rcases ν₀ with ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ a b =>
    rw [SimpleGraph.mem_orientationSinks, SimpleGraph.isOrientationSink_mk] at he
    intro h0
    have hval := congr_fun (congr_fun h0 a) b
    change evalLifted p H incoming w a b = 0 at hval
    rw [evalLifted_of_sink p H incoming w he.1 he.2.1 he.2.2] at hval
    exact hν₀ (by simpa using hval)
  have heq_stress : IsEquilibriumStress G p ω := by
    refine ⟨⟨hsymm, fun i j hij ↦ hzero i j fun h ↦ hij (H.adj_sub h)⟩, fun a ↦ ?_⟩
    by_cases ha : a ∈ H.verts
    · obtain ⟨hsub_a, hcard_a⟩ := hΓ.1 a ha
      have hden_a : ∀ b ∈ incoming a, arrowDen M incoming a b ≠ 0 := fun b hb ↦
        arrowDen_liftedVec_ne_zero hp hd hsub_a hcard_a hb
      let hout := Finset.univ.filter (fun c ↦ H.Adj a c ∧ c ∉ incoming a)
      choose lc hlc using fun c ↦ cramer_arrowRatio_add_eq_smul hd M incoming hcard_a hden_a c
      have hsum_M : ∑ b ∈ incoming a, ω a b • M b + ∑ c ∈ hout, ω a c • M c =
          (∑ c ∈ hout, ω a c * lc c) • M a := by
        calc ∑ b ∈ incoming a, ω a b • M b + ∑ c ∈ hout, ω a c • M c
            = ∑ b ∈ incoming a, (∑ c ∈ hout, arrowRatio M incoming a b c * ω a c) • M b +
                ∑ c ∈ hout, ω a c • M c := by
              congr 1
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              dsimp only [ω]
              convert congrArg (· • M b) (evalLifted_rec hΓ.2.2 p w (hsub_a hb) hb)
          _ = ∑ c ∈ hout,
                ω a c • (M c + ∑ b ∈ incoming a, arrowRatio M incoming a b c • M b) := by
              simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, smul_add,
                Finset.sum_add_distrib]
              rw [Finset.sum_comm]
              simp_rw [mul_comm (arrowRatio M incoming a _ _) (ω a _)]
              abel
          _ = (∑ c ∈ hout, ω a c * lc c) • M a := by
              rw [Finset.sum_congr rfl fun c _ ↦ by rw [hlc c, smul_smul], ← Finset.sum_smul]
      have hdisj : Disjoint (incoming a) hout := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_filter.mp hx2).2.2 hx1
      have hsum_last : ∑ v : V, ω a v = ∑ c ∈ hout, ω a c * lc c := by
        have h1 := congr_fun hsum_M (Fin.last d)
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M,
          liftedVec_last, mul_one] at h1
        have hunion :
            ∑ b ∈ incoming a, ω a b + ∑ c ∈ hout, ω a c = ∑ v : V, ω a v := by
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_subset (Finset.subset_univ _)
            fun v _ hv ↦ hzero a v fun hadj ↦ hv ?_
          by_cases hvin : v ∈ incoming a
          · exact Finset.mem_union_left _ hvin
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj, hvin⟩)
        linarith
      have hsum_vec : ∑ v : V, ω a v • p v = (∑ c ∈ hout, ω a c * lc c) • p a := by
        ext k
        have hk := congr_fun hsum_M k.castSucc
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M,
          liftedVec_castSucc] at hk
        have hunion : ∑ b ∈ incoming a, ω a b * p b k + ∑ c ∈ hout, ω a c * p c k =
            ∑ v : V, ω a v * p v k := by
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
          rw [hzero a v fun hadj ↦ hv (by
            by_cases hvin : v ∈ incoming a
            · exact Finset.mem_union_left _ hvin
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj, hvin⟩)), zero_mul]
        let proj : EuclideanSpace ℝ (Fin d) →+ ℝ :=
          { toFun := fun z ↦ z k
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        have hproj : (∑ v : V, ω a v • p v) k = ∑ v : V, ω a v * p v k := by
          change proj (∑ v : V, ω a v • p v) = _
          rw [map_sum]
          rfl
        change (∑ v : V, ω a v • p v) k = ((∑ c ∈ hout, ω a c * lc c) • p a) k
        rw [hproj]
        simp only [PiLp.smul_apply, smul_eq_mul]
        linarith
      calc ∑ v : V, ω a v • (p a - p v)
          = (∑ v : V, ω a v) • p a - ∑ v : V, ω a v • p v := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        _ = 0 := by rw [hsum_last, hsum_vec, sub_self]
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hzero a v (fun h ↦ ha h.fst_mem), zero_smul]
  exact ⟨ω, heq_stress, hω_ne, hzero⟩

/-- **Equilibrium stress to weak-orientation balancing**: if `(G, p)` is in general position and
admits an equilibrium stress `ω` nonzero on some edge of `H`, then every weak $d$-orientation
`(H, incoming)` on `G` is balanced at `p`. -/
theorem IsEquilibriumStress.isBalancedAt [Fintype V] [LinearOrder V] {d : ℕ}
    (hd : 1 ≤ d) {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    (hΓ : G.IsWeakDOrientation d H incoming) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω)
    (hH_zero : ∀ u v : V, ¬ H.Adj u v → ω u v = 0)
    (hne : ∃ u v : V, H.Adj u v ∧ ω u v ≠ 0) :
    IsBalancedAt (liftedVec (fun v j ↦ p v j)) H incoming := by
  classical
  let M : V → Fin (d + 1) → ℝ := liftedVec (fun v j ↦ p v j)
  let w : G.orientationSinks H incoming → ℝ := fun ν ↦
    Sym2.lift ⟨fun u v ↦ ω u v, fun u v ↦ hω.1.symm u v⟩ ν.1
  have hω_inc : ∀ a b : V, H.Adj a b → b ∈ incoming a →
      ω a b = ∑ ν : G.orientationSinks H incoming, incPathSum M H incoming a b ν.1 * w ν := by
    intro a
    refine (wellFounded_flip_streamRel hΓ.2.2).induction
      (C := fun x ↦ ∀ b, H.Adj x b → b ∈ incoming x →
        ω x b = ∑ ν : G.orientationSinks H incoming, incPathSum M H incoming x b ν.1 * w ν)
      a fun x ih b hadj hb ↦ ?_
    have hx : x ∈ H.verts := hadj.fst_mem
    obtain ⟨hsub_x, hcard_x⟩ := hΓ.1 x hx
    have hden_x : ∀ y ∈ incoming x, arrowDen M incoming x y ≠ 0 := fun y hy ↦
      arrowDen_liftedVec_ne_zero hp hd hsub_x hcard_x hy
    let hout := Finset.univ.filter (fun c ↦ H.Adj x c ∧ c ∉ incoming x)
    have hdisj : Disjoint (incoming x) hout := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
      (Finset.mem_filter.mp hz2).2.2 hz1
    have hsum_vec : ∑ v : V, ω x v • p v = (∑ v : V, ω x v) • p x := by
      have h2 := hω.2 x
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h2
      exact (sub_eq_zero.mp h2).symm
    have hsum_M : ∑ b' ∈ incoming x, ω x b' • M b' + ∑ c ∈ hout, ω x c • M c =
        (∑ v : V, ω x v) • M x := by
      have hunion : ∑ b' ∈ incoming x, ω x b' • M b' + ∑ c ∈ hout, ω x c • M c =
          ∑ v : V, ω x v • M v := by
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        rw [hH_zero x v fun hadj' ↦ hv (by
          by_cases hvin : v ∈ incoming x
          · exact Finset.mem_union_left _ hvin
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj', hvin⟩)), zero_smul]
      rw [hunion]
      ext i
      by_cases hi : i = Fin.last d
      · subst hi
        simp [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        have hj := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hsum_vec
        let proj : EuclideanSpace ℝ (Fin d) →+ ℝ :=
          { toFun := fun z ↦ z j
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        have hproj : (∑ v : V, ω x v • p v) j = ∑ v : V, ω x v * p v j := by
          change proj (∑ v : V, ω x v • p v) = _
          rw [map_sum]
          rfl
        change (∑ v : V, ω x v • p v) j = ((∑ v : V, ω x v) • p x) j at hj
        rw [hproj] at hj
        simpa [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hcoeff := coeff_eq_sum_arrowRatio_of_sum_eq_zero hd M incoming hcard_x hden_x
      (ω x) (∑ v : V, ω x v) hout hsum_M hb
    rw [hcoeff]
    symm
    rw [Finset.sum_congr rfl fun ν _ ↦ by
      rw [incPathSum_eq M H incoming hΓ.2.2 hadj hb ν.1, Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcx := (Finset.mem_filter.mp hc).2
    rw [Finset.sum_congr rfl fun ν _ ↦ mul_assoc _ _ _, ← Finset.mul_sum]
    congr 1
    by_cases hxc : x ∈ incoming c
    · simp only [hxc, ite_true]
      rw [hω.1.symm x c]
      exact (ih c ⟨hcx.1, hcx.2, hxc⟩ x hcx.1.symm hxc).symm
    · simp only [hxc, ite_false]
      have hs : G.IsOrientationSink H incoming s(x, c) :=
        SimpleGraph.isOrientationSink_mk.mpr ⟨hcx.1, hcx.2, hxc⟩
      let νc : G.orientationSinks H incoming :=
        ⟨s(x, c), SimpleGraph.mem_orientationSinks.mpr hs⟩
      rw [Finset.sum_eq_single νc]
      · simp [νc, w]
      · intro ν _ hne'
        have hne'' : s(x, c) ≠ ν.1 := fun h ↦ hne' (Subtype.ext h.symm)
        simp [hne'']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨u, v, huv, hne_uv⟩ := hne
    rcases SimpleGraph.edge_classification_trichotomy (H := H) (incoming := incoming)
        (SimpleGraph.Subgraph.mem_edgeSet.mpr huv) with hsrc | hstr | hsnk
    · rw [SimpleGraph.isOrientationSource_mk] at hsrc
      have hval := hω_inc u v huv hsrc.2.1
      simp only [hw0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hval
      exact hne_uv hval
    · rw [SimpleGraph.isOrientationStream_mk] at hstr
      rcases hstr.2 with ⟨hvu, _⟩ | ⟨huv', _⟩
      · have hval := hω_inc u v huv hvu
        simp only [hw0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hval
        exact hne_uv hval
      · have hval := hω_inc v u huv.symm huv'
        simp only [hw0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hval
        exact hne_uv (hω.1.symm u v ▸ hval)
    · have h0 := congr_fun hw0 ⟨s(u, v), SimpleGraph.mem_orientationSinks.mpr hsnk⟩
      simp only [w, Sym2.lift_mk, Pi.zero_apply] at h0
      exact hne_uv h0
  have hsinks_ne : Nonempty (G.orientationSinks H incoming) := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    exact hw_ne (funext fun ν ↦ (IsEmpty.false ν).elim)
  refine ⟨hsinks_ne, w, hw_ne, ?_⟩
  ext μ
  rcases μ with ⟨e, he⟩
  rw [SimpleGraph.mem_orientationSources] at he
  induction e using Sym2.inductionOn with | _ u v =>
  rw [SimpleGraph.isOrientationSource_mk] at he
  simp only [balancingMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  change ∑ ν : G.orientationSinks H incoming, sourcePathSum M H incoming s(u, v) ν.1 * w ν = 0
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [sum_sourcePathSum_sub_eq M H incoming w hlt, ← hω_inc u v he.1 he.2.1,
      ← hω_inc v u he.1.symm he.2.2, hω.1.symm u v, sub_self]
  · exact (H.loopless.irrefl u he.1).elim
  · rw [Sym2.eq_swap, sum_sourcePathSum_sub_eq M H incoming w hgt,
      ← hω_inc v u he.1.symm he.2.2, ← hω_inc u v he.1 he.2.1, hω.1.symm u v, sub_self]

/-- **Equilibrium stress to $d$-orientation balancing**: at a general-position configuration `p`,
any nonzero equilibrium stress of `G` balances every ordinary $d$-orientation `(H, incoming)` of
`G`. -/
theorem IsEquilibriumStress.isBalancedAt_of_isDOrientation [Fintype V] [LinearOrder V]
    {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    (hΓ : G.IsDOrientation d H incoming) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (hne : ω ≠ 0) :
    IsBalancedAt (liftedVec (fun v j ↦ p v j)) H incoming := by
  have hH_zero : ∀ u v : V, ¬ H.Adj u v → ω u v = 0 := fun u v huv ↦ by
    rw [hΓ.1] at huv
    exact hω.eq_zero_of_not_mem_coreSubgraph hp huv
  have hne_H : ∃ u v : V, H.Adj u v ∧ ω u v ≠ 0 := by
    by_contra! hall
    apply hne; ext u v
    by_cases hadj : H.Adj u v
    · exact hall u v hadj
    · exact hH_zero u v hadj
  exact hω.isBalancedAt hd hΓ.isWeakDOrientation hp hH_zero hne_H

/-- **Balancing--stress equivalence for $d$-orientations**: at an affinely independent
(general-position) configuration `p`, a $d$-orientation `(H, incoming)` on `G` is balanced if and
only if `(G, p)` admits a nonzero equilibrium stress. -/
theorem isBalancedAt_iff_exists_isEquilibriumStress_ne_zero [Fintype V] [LinearOrder V]
    {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph V} {H : G.Subgraph} {incoming : V → Finset V}
    (hΓ : G.IsDOrientation d H incoming) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) :
    IsBalancedAt (liftedVec (fun v j ↦ p v j)) H incoming ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧ ω ≠ 0 :=
  ⟨fun hbal ↦
      let ⟨ω, hω, hne, _⟩ :=
        hbal.exists_isEquilibriumStress_ne_zero hd hΓ.isWeakDOrientation hp
      ⟨ω, hω, hne⟩,
    fun ⟨_, hω, hne⟩ ↦ hω.isBalancedAt_of_isDOrientation hd hΓ hp hne⟩

end BalancingStressEquivalence

section Witnesses

/-- Positive witness: at any general-position configuration of `Fin 4` in $\mathbb{R}^2$, the
canonical $2$-orientation `SimpleGraph.topFinFourTwoIncoming` on $K_4$ is balanced. -/
theorem isBalancedAt_topFinFourTwo {p : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) :
    IsBalancedAt (liftedVec (fun v j ↦ p v j)) (⊤ : (⊤ : SimpleGraph (Fin 4)).Subgraph)
      SimpleGraph.topFinFourTwoIncoming := by
  have hnot_str : ¬ ∀ ω : Fin 4 → Fin 4 → ℝ,
      IsEquilibriumStress (⊤ : SimpleGraph (Fin 4)) p ω → ω = 0 := by
    intro hall
    have hrn :=
      SimpleGraph.finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap
        (⊤ : SimpleGraph (Fin 4)) p
    have hle := (⊤ : SimpleGraph (Fin 4)).finrank_range_asimowRothRigidityMap_le_rigidityRank p
    have hle2 := (⊤ : SimpleGraph (Fin 4)).rigidityRank_add_choose_le (d := 2) (by decide)
    have hcard : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hchoose : (2 + 1).choose 2 = 3 := by decide
    have hcard4 : Fintype.card (Fin 4) = 4 := rfl
    rw [hchoose, hcard4] at hle2
    have hpos :
        0 < Module.finrank ℝ (equilibriumStressSubmodule (⊤ : SimpleGraph (Fin 4)) p) := by
      omega
    have hne : (equilibriumStressSubmodule (⊤ : SimpleGraph (Fin 4)) p) ≠ ⊥ :=
      fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨ω, hω, hω_ne⟩ := hne
    exact hω_ne (hall ω hω)
  push Not at hnot_str
  obtain ⟨ω, hω, hω_ne⟩ := hnot_str
  exact hω.isBalancedAt_of_isDOrientation (by decide)
    SimpleGraph.isDOrientation_topFinFourTwo hp hω_ne

/-- Negative witness: the all-desert $3$-core of $K_3$ is never balanced. -/
theorem not_isBalancedAt_topFinThreeThree (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsBalancedAt (liftedVec (fun v j ↦ p v j))
      ((⊤ : SimpleGraph (Fin 3)).coreSubgraph 3) (fun _ ↦ ∅) := by
  rw [SimpleGraph.coreSubgraph_topFinThreeThree]
  exact not_isBalancedAt_bot _ _

end Witnesses

end EuclideanGeometry
