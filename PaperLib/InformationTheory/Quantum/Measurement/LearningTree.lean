module

public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Adaptive Quantum Learning Trees and Rank-One Measurements

Finite-dimensional mathematical framework for adaptive quantum learning protocols over $\mathbb{C}$:

- **Pure-state density operators and quadratic forms**: `PaperLib.Matrix.pureDensity`
  ($|\phi\rangle\langle\phi|$) and `PaperLib.Matrix.quadFormRe` ($\mathrm{Re}\,\langle\phi,
  A\phi\rangle$), together with Hermiticity, positive semidefiniteness, trace normalization, and
  trace-pairing identities.
- **Rank-one POVMs**: `PaperLib.Matrix.RankOnePOVM d V`, representing positive operator-valued
  measures $M_s = w_s |\phi_s\rangle\langle\phi_s|$ with $w_s \ge 0$, $\|\phi_s\|_2 = 1$, and
  $\sum_{s \in V} w_s |\phi_s\rangle\langle\phi_s| = I_d$, with conversion
  `PaperLib.Matrix.RankOnePOVM.toPOVM` and Born-rule evaluation on arbitrary states and on the
  maximally mixed state $I_d / |d|$.
- **Adaptive state-learning trees**: `PaperLib.Matrix.POVM.StateLearningTree d V T` and
  `PaperLib.Matrix.POVM.RankOneStateLearningTree d V T` for $T$-round adaptive measurement trees,
  with transcript probability distributions `leafProb`, normalization `sum_leafProb_eq_one`, exact
  likelihood-ratio factorization relative to $I_d / |d|$ (`leafProb_eq_inv_card_smul_one_mul`), and
  perturbation product expansion (`leafProb_perturbation_eq`).
- **Adaptive channel-learning trees**: `PaperLib.Matrix.POVM.ChannelLearningTree d anc V T` for
  $T$-round ancilla-assisted adaptive channel queries via `PaperLib.QuantumChannel.tensorId`, with
  transcript normalization `sum_leafProb_eq_one` for every completely positive trace-preserving
  (CPTP) map.
- **Bounded-quantum-memory learning trees**: `PaperLib.Matrix.POVM.BoundedMemoryTree d dM V T`
  modeling $T$-round protocols with a $d_M$-dimensional quantum memory register updated via joint
  Kraus operators and partial trace (`Matrix.partialTraceLeft`), with positivity and trace
  normalization.
- **Concrete witnesses**: positive `Fin 2` witnesses for all four tree/POVM structures and a
  negative witness showing `PaperLib.Matrix.pureDensity (0 : Fin 2 → ℂ)` is not a density matrix.

## Main definitions

- `PaperLib.Matrix.pureDensity`, `PaperLib.Matrix.quadFormRe`, `PaperLib.Matrix.RankOnePOVM`,
  `PaperLib.Matrix.RankOnePOVM.toPOVM`, `PaperLib.Matrix.computationalBasisRankOnePOVM`.
- `PaperLib.Matrix.POVM.prefixTranscript`, `PaperLib.Matrix.POVM.StateLearningTree`,
  `PaperLib.Matrix.POVM.StateLearningTree.leafProb`,
  `PaperLib.Matrix.POVM.RankOneStateLearningTree`,
  `PaperLib.Matrix.POVM.RankOneStateLearningTree.toStateLearningTree`,
  `PaperLib.Matrix.POVM.RankOneStateLearningTree.leafProb`.
- `PaperLib.Matrix.POVM.ChannelLearningTree`,
  `PaperLib.Matrix.POVM.ChannelLearningTree.leafProb`,
  `PaperLib.Matrix.POVM.BoundedMemoryTree`, `PaperLib.Matrix.POVM.BoundedMemoryTree.memStep`,
  `PaperLib.Matrix.POVM.BoundedMemoryTree.nodeState`,
  `PaperLib.Matrix.POVM.BoundedMemoryTree.leafState`,
  `PaperLib.Matrix.POVM.BoundedMemoryTree.leafProb`.

## Main results

- `PaperLib.Matrix.isDensityMatrix_pureDensity`, `PaperLib.Matrix.trace_pureDensity_mul`,
  `PaperLib.Matrix.re_trace_pureDensity_mul`.
- `PaperLib.Matrix.RankOnePOVM.toPOVM_prob_eq`, `PaperLib.Matrix.RankOnePOVM.sum_weight_eq_card`,
  `PaperLib.Matrix.RankOnePOVM.toPOVM_prob_inv_card_smul_one`.
- `PaperLib.Matrix.POVM.StateLearningTree.sum_leafProb_eq_one`,
  `PaperLib.Matrix.POVM.RankOneStateLearningTree.leafProb_eq_inv_card_smul_one_mul`,
  `PaperLib.Matrix.POVM.RankOneStateLearningTree.leafProb_perturbation_eq`,
  `PaperLib.Matrix.POVM.ChannelLearningTree.sum_leafProb_eq_one`,
  `PaperLib.Matrix.POVM.BoundedMemoryTree.sum_leafProb_eq_one`.
- `PaperLib.Matrix.exists_rankOnePOVM_fin_two`,
  `PaperLib.Matrix.POVM.exists_rankOneStateLearningTree_fin_two`,
  `PaperLib.Matrix.POVM.exists_channelLearningTree_fin_two`,
  `PaperLib.Matrix.POVM.exists_boundedMemoryTree_fin_two`,
  `PaperLib.Matrix.not_isDensityMatrix_pureDensity_zero`.

## References

- H.-Y. Huang, R. Kueng, and J. P. Preskill, *Information-Theoretic Bounds on Quantum Advantage in
  Machine Learning*, Phys. Rev. Lett. 126, 190505 (2021), doi:10.1103/physrevlett.126.190505.
- P. Busch, P. J. Lahti, J.-P. Pellonpää, and K. Ylinen, *Quantum Measurement*, Springer (2016),
  doi:10.1007/978-3-319-43389-9.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

section PureDensity

variable {d : Type*}

/-- The rank-one outer product `|v⟩⟨v|` on `Matrix d d ℂ` with `(i, j)` entry `v i * star (v j)`. -/
def pureDensity (v : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

/-- Definitional expansion of `PaperLib.Matrix.pureDensity`. -/
theorem pureDensity_def (v : d → ℂ) :
    pureDensity v = Matrix.of fun i j ↦ v i * star (v j) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.pureDensity`. -/
@[simp, grind =]
theorem pureDensity_apply (v : d → ℂ) (i j : d) :
    pureDensity v i j = v i * star (v j) := by rfl

/-- `PaperLib.Matrix.pureDensity v` is conjugate-transpose invariant. -/
@[simp]
theorem pureDensity_conjTranspose (v : d → ℂ) : (pureDensity v)ᴴ = pureDensity v := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `PaperLib.Matrix.pureDensity v` is Hermitian. -/
theorem isHermitian_pureDensity (v : d → ℂ) : (pureDensity v).IsHermitian :=
  pureDensity_conjTranspose v

/-- `PaperLib.Matrix.pureDensity v` is positive semidefinite. -/
theorem posSemidef_pureDensity [Finite d] (v : d → ℂ) : (pureDensity v).PosSemidef := by
  cases nonempty_fintype d
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_pureDensity v) fun x ↦ ?_
  have hfac : star x ⬝ᵥ (pureDensity v).mulVec x =
      star (∑ j : d, star (v j) * x j) * (∑ j : d, star (v j) * x j) := by
    simp only [dotProduct, Matrix.mulVec, pureDensity_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfac]
  exact star_mul_self_nonneg _

/-- The trace of `PaperLib.Matrix.pureDensity v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem trace_pureDensity [Fintype d] (v : d → ℂ) :
    (pureDensity v).trace = ∑ i : d, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- If `∑ i, ‖v i‖ ^ 2 = 1`, then `PaperLib.Matrix.pureDensity v` is a density matrix. -/
theorem isDensityMatrix_pureDensity [Fintype d] {v : d → ℂ} (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) :
    (pureDensity v).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨posSemidef_pureDensity v, ?_⟩
  rw [trace_pureDensity, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

/-- Trace pairing `(pureDensity v * A).trace = star v ⬝ᵥ A.mulVec v`. -/
theorem trace_pureDensity_mul [Fintype d] (v : d → ℂ) (A : Matrix d d ℂ) :
    (pureDensity v * A).trace = star v ⬝ᵥ A.mulVec v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Trace pairing `(A * pureDensity v).trace = star v ⬝ᵥ A.mulVec v`. -/
theorem trace_mul_pureDensity [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) :
    (A * pureDensity v).trace = star v ⬝ᵥ A.mulVec v := by
  rw [Matrix.trace_mul_comm, trace_pureDensity_mul]

/-- Real part of the quadratic form `⟨v, A v⟩ = star v ⬝ᵥ A.mulVec v`. -/
def quadFormRe [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ A.mulVec v)

/-- Definitional expansion of `PaperLib.Matrix.quadFormRe`. -/
theorem quadFormRe_def [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) :
    quadFormRe A v = Complex.re (star v ⬝ᵥ A.mulVec v) := by rfl

/-- Evaluation lemma for `PaperLib.Matrix.quadFormRe`. -/
@[simp]
theorem quadFormRe_apply [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) :
    quadFormRe A v = Complex.re (star v ⬝ᵥ A.mulVec v) := by rfl

/-- For the identity matrix, `quadFormRe 1 v = ∑ i, ‖v i‖ ^ 2`. -/
theorem quadFormRe_one [Fintype d] [DecidableEq d] (v : d → ℂ) :
    quadFormRe (1 : Matrix d d ℂ) v = ∑ i : d, ‖v i‖ ^ 2 := by
  simp only [quadFormRe_def, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- `PaperLib.Matrix.quadFormRe` is additive in the matrix argument. -/
theorem quadFormRe_add [Fintype d] (A B : Matrix d d ℂ) (v : d → ℂ) :
    quadFormRe (A + B) v = quadFormRe A v + quadFormRe B v := by
  simp [Matrix.add_mulVec, dotProduct_add]

/-- `PaperLib.Matrix.quadFormRe` is homogeneous under real scalar multiplication. -/
theorem quadFormRe_smul_real [Fintype d] (c : ℝ) (A : Matrix d d ℂ) (v : d → ℂ) :
    quadFormRe (c • A) v = c * quadFormRe A v := by
  have hsmul : (c • A : Matrix d d ℂ) = (c : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [quadFormRe_def, hsmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, quadFormRe_def]

/-- `Complex.re (pureDensity v * A).trace` equals `quadFormRe A v`. -/
theorem re_trace_pureDensity_mul [Fintype d] (v : d → ℂ) (A : Matrix d d ℂ) :
    Complex.re (pureDensity v * A).trace = quadFormRe A v := by
  rw [trace_pureDensity_mul, quadFormRe_def]

/-- `Complex.re (A * pureDensity v).trace` equals `quadFormRe A v`. -/
theorem re_trace_mul_pureDensity [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) :
    Complex.re (A * pureDensity v).trace = quadFormRe A v := by
  rw [trace_mul_pureDensity, quadFormRe_def]

/-- `quadFormRe A v` is nonnegative whenever `A` is positive semidefinite. -/
theorem quadFormRe_nonneg [Fintype d] {A : Matrix d d ℂ} (hA : A.PosSemidef) (v : d → ℂ) :
    0 ≤ quadFormRe A v :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

end PureDensity

section RankOnePOVM

/-- A rank-one Positive Operator-Valued Measure on `Matrix d d ℂ` with finite outcome set `V`:
weighted rank-one projectors `weight s • pureDensity (state s)` summing to the identity. -/
structure RankOnePOVM (d V : Type*) [Fintype d] [DecidableEq d] [Fintype V] where
  /-- Nonnegative scalar weight associated with each outcome `s : V`. -/
  weight : V → ℝ
  /-- Each weight is nonnegative. -/
  weight_nonneg : ∀ s, 0 ≤ weight s
  /-- Unit vector associated with each outcome `s : V`. -/
  state : V → (d → ℂ)
  /-- Each outcome vector has Euclidean norm squared `1`. -/
  state_norm_sq : ∀ s, ∑ i : d, ‖state s i‖ ^ 2 = 1
  /-- The weighted rank-one projectors sum to the identity operator. -/
  complete : ∑ s : V, (weight s : ℂ) • pureDensity (state s) = 1

namespace RankOnePOVM

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V]

/-- Convert a `RankOnePOVM d V` into a general `PaperLib.Matrix.POVM d V ℂ`. -/
def toPOVM (M : RankOnePOVM d V) : POVM d V ℂ where
  op s := (M.weight s : ℂ) • pureDensity (M.state s)
  posSemidef s := by
    have hsmul : (M.weight s : ℂ) • pureDensity (M.state s) =
        M.weight s • pureDensity (M.state s) := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact (posSemidef_pureDensity (M.state s)).smul (M.weight_nonneg s)
  sum_eq_one := M.complete

/-- Definitional expansion of `RankOnePOVM.toPOVM`. -/
theorem toPOVM_def (M : RankOnePOVM d V) :
    M.toPOVM =
      ⟨fun s ↦ (M.weight s : ℂ) • pureDensity (M.state s),
        fun s ↦ by
          have hsmul : (M.weight s : ℂ) • pureDensity (M.state s) =
              M.weight s • pureDensity (M.state s) := by
            ext i j
            simp [Complex.real_smul]
          rw [hsmul]
          exact (posSemidef_pureDensity (M.state s)).smul (M.weight_nonneg s),
        M.complete⟩ := by rfl

/-- Evaluation of `M.toPOVM` at outcome `s`. -/
@[simp]
theorem toPOVM_apply (M : RankOnePOVM d V) (s : V) :
    M.toPOVM s = (M.weight s : ℂ) • pureDensity (M.state s) := by rfl

/-- Born-rule probability of outcome `s` under `M.toPOVM` on `ρ`. -/
theorem toPOVM_prob_eq (M : RankOnePOVM d V) (ρ : Matrix d d ℂ) (s : V) :
    M.toPOVM.prob ρ s = M.weight s * quadFormRe ρ (M.state s) := by
  rw [POVM.prob_def, toPOVM_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change Complex.re ((M.weight s : ℂ) * (pureDensity (M.state s) * ρ).trace) = _
  rw [Complex.re_ofReal_mul, re_trace_pureDensity_mul]

/-- The weights of a rank-one POVM sum to the Hilbert space dimension `Fintype.card d`. -/
theorem sum_weight_eq_card (M : RankOnePOVM d V) :
    ∑ s : V, M.weight s = Fintype.card d := by
  have htr : (∑ s : V, (M.weight s : ℂ) • pureDensity (M.state s)).trace =
      (1 : Matrix d d ℂ).trace := congrArg Matrix.trace M.complete
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_pureDensity,
    ← Complex.ofReal_sum, M.state_norm_sq, Complex.ofReal_one, mul_one,
    Matrix.trace_one] at htr
  exact Complex.ofReal_injective htr

/-- On the maximally mixed state `(Fintype.card d : ℝ)⁻¹ • 1`, outcome `s` occurs with probability
`M.weight s / Fintype.card d`. -/
theorem toPOVM_prob_inv_card_smul_one (M : RankOnePOVM d V) (s : V) :
    M.toPOVM.prob ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) s =
      M.weight s / Fintype.card d := by
  rw [toPOVM_prob_eq, quadFormRe_smul_real, quadFormRe_one, M.state_norm_sq, mul_one,
    div_eq_mul_inv]

end RankOnePOVM

end RankOnePOVM

namespace POVM

section Transcript

/-- Restriction of a length-`T` outcome transcript `ℓ : Fin T → V` to the prefix of length
`t.1` before round `t : Fin T`. -/
def prefixTranscript {T : ℕ} {V : Type*} (ℓ : Fin T → V) (t : Fin T) : Fin t → V :=
  fun i ↦ ℓ ⟨i.1, Nat.lt_trans i.2 t.2⟩

/-- Definitional expansion of `PaperLib.Matrix.POVM.prefixTranscript`. -/
theorem prefixTranscript_def {T : ℕ} {V : Type*} (ℓ : Fin T → V) (t : Fin T) :
    prefixTranscript ℓ t = fun i ↦ ℓ ⟨i.1, Nat.lt_trans i.2 t.2⟩ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.POVM.prefixTranscript`. -/
@[simp]
theorem prefixTranscript_apply {T : ℕ} {V : Type*} (ℓ : Fin T → V) (t : Fin T) (i : Fin t) :
    prefixTranscript ℓ t i = ℓ ⟨i.1, Nat.lt_trans i.2 t.2⟩ := by rfl

private theorem sum_prod_povm_prob_state_eq_one {d V : Type*} [Fintype d] [DecidableEq d]
    [Fintype V] :
    ∀ (T : ℕ) (M : (t : Fin T) → (Fin t → V) → POVM d V ℂ)
      (σ : (t : Fin T) → (Fin t → V) → Matrix d d ℂ),
      (∀ t h, (σ t h).IsDensityMatrix) →
      ∑ ℓ : Fin T → V,
        ∏ t : Fin T, (M t (prefixTranscript ℓ t)).prob (σ t (prefixTranscript ℓ t)) (ℓ t) = 1
  | 0, _, _, _ => by simp
  | T + 1, M, σ, hσ => by
      rw [← (Fin.snocEquiv fun _ : Fin (T + 1) ↦ V).sum_comp]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ (h : Fin T → V) (s : V),
          (∏ t : Fin (T + 1),
            (M t (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) t)).prob
              (σ t (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) t))
              (Fin.snoc (α := fun _ ↦ V) h s t)) =
          (∏ t : Fin T,
            (M t.castSucc (prefixTranscript h t)).prob
              (σ t.castSucc (prefixTranscript h t)) (h t)) *
          (M (Fin.last T) h).prob (σ (Fin.last T) h) s := by
        intro h s
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have hp : prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) t.castSucc =
              prefixTranscript h t := by
            ext i
            simp [prefixTranscript_apply, Fin.snoc, Nat.lt_trans i.2 t.2]
          have hval : Fin.snoc (α := fun _ ↦ V) h s t.castSucc = h t := by
            simp [Fin.snoc, t.2]
          rw [hp, hval]
        · have hpLast : prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) (Fin.last T) = h := by
            ext i
            simp [prefixTranscript_apply, Fin.snoc]
          have hvalLast : Fin.snoc (α := fun _ ↦ V) h s (Fin.last T) = s :=
            Fin.snoc_last (n := T) (α := fun _ ↦ V) s h
          change (M (Fin.last T)
              (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) (Fin.last T))).prob
            (σ (Fin.last T)
              (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) (Fin.last T)))
            (Fin.snoc (α := fun _ ↦ V) h s (Fin.last T)) = _
          rw [hpLast, hvalLast]
      simp only [Fin.snocEquiv_apply]
      have hsum_eq :
          (∑ h : Fin T → V, ∑ s : V,
            (∏ t : Fin (T + 1),
              (M t (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) t)).prob
                (σ t (prefixTranscript (Fin.snoc (α := fun _ ↦ V) h s) t))
                (Fin.snoc (α := fun _ ↦ V) h s t))) =
          ∑ h : Fin T → V,
            (∏ t : Fin T,
              (M t.castSucc (prefixTranscript h t)).prob
                (σ t.castSucc (prefixTranscript h t)) (h t)) *
            ∑ s : V, (M (Fin.last T) h).prob (σ (Fin.last T) h) s := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ hterm h s
      rw [hsum_eq]
      have hinner : ∀ h : Fin T → V,
          ∑ s : V, (M (Fin.last T) h).prob (σ (Fin.last T) h) s = 1 := fun h ↦
        (M (Fin.last T) h).sum_prob_eq_one (hσ (Fin.last T) h)
      simp_rw [hinner, mul_one]
      exact sum_prod_povm_prob_state_eq_one T (fun t h ↦ M t.castSucc h)
        (fun t h ↦ σ t.castSucc h) (fun t h ↦ hσ t.castSucc h)

end Transcript

section StateLearningTree

/-- A `T`-round adaptive quantum state-learning tree on `Matrix d d ℂ` with outcome alphabet `V`:
at round `t : Fin T`, given the history `h : Fin t → V`, the learner applies `povm t h`. -/
structure StateLearningTree (d V : Type*) [Fintype d] [DecidableEq d] [Fintype V] (T : ℕ) where
  /-- Adaptive POVM selected at round `t` given prior outcome transcript `h`. -/
  povm : (t : Fin T) → (Fin t → V) → POVM d V ℂ

namespace StateLearningTree

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V] {T : ℕ}

/-- Probability of observing full outcome transcript `ℓ : Fin T → V` when measuring copies of `ρ`
along the adaptive tree `𝒯`. -/
def leafProb (𝒯 : StateLearningTree d V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) : ℝ :=
  ∏ t : Fin T, (𝒯.povm t (prefixTranscript ℓ t)).prob ρ (ℓ t)

/-- Definitional expansion of `StateLearningTree.leafProb`. -/
theorem leafProb_def (𝒯 : StateLearningTree d V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb ρ ℓ = ∏ t : Fin T, (𝒯.povm t (prefixTranscript ℓ t)).prob ρ (ℓ t) := by rfl

/-- Leaf transcript probabilities are nonnegative for positive semidefinite `ρ`. -/
theorem leafProb_nonneg (𝒯 : StateLearningTree d V T) {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (ℓ : Fin T → V) :
    0 ≤ 𝒯.leafProb ρ ℓ :=
  Finset.prod_nonneg fun t _ ↦ (𝒯.povm t (prefixTranscript ℓ t)).prob_nonneg hρ (ℓ t)

/-- For any density matrix `ρ`, the leaf probabilities of `𝒯` sum to `1`. -/
theorem sum_leafProb_eq_one (𝒯 : StateLearningTree d V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∑ ℓ : Fin T → V, 𝒯.leafProb ρ ℓ = 1 :=
  sum_prod_povm_prob_state_eq_one T 𝒯.povm (fun _ _ ↦ ρ) (fun _ _ ↦ hρ)

end StateLearningTree

/-- A `T`-round adaptive state-learning tree in which every node performs a rank-one POVM. -/
structure RankOneStateLearningTree (d V : Type*) [Fintype d] [DecidableEq d] [Fintype V]
    (T : ℕ) where
  /-- Adaptive rank-one POVM selected at round `t` given prior outcome transcript `h`. -/
  povm : (t : Fin T) → (Fin t → V) → RankOnePOVM d V

namespace RankOneStateLearningTree

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V] {T : ℕ}

/-- View a `RankOneStateLearningTree` as a general `StateLearningTree`. -/
def toStateLearningTree (𝒯 : RankOneStateLearningTree d V T) : StateLearningTree d V T where
  povm t h := (𝒯.povm t h).toPOVM

/-- Definitional expansion of `RankOneStateLearningTree.toStateLearningTree`. -/
theorem toStateLearningTree_def (𝒯 : RankOneStateLearningTree d V T) :
    𝒯.toStateLearningTree = ⟨fun t h ↦ (𝒯.povm t h).toPOVM⟩ := by rfl

/-- Evaluation of `𝒯.toStateLearningTree.povm` at node `(t, h)`. -/
@[simp]
theorem toStateLearningTree_povm (𝒯 : RankOneStateLearningTree d V T) (t : Fin T)
    (h : Fin t → V) :
    𝒯.toStateLearningTree.povm t h = (𝒯.povm t h).toPOVM := by rfl

/-- Leaf transcript probability of a rank-one state-learning tree on state `ρ`. -/
def leafProb (𝒯 : RankOneStateLearningTree d V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) : ℝ :=
  𝒯.toStateLearningTree.leafProb ρ ℓ

/-- Definitional expansion of `RankOneStateLearningTree.leafProb`. -/
theorem leafProb_def (𝒯 : RankOneStateLearningTree d V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb ρ ℓ = 𝒯.toStateLearningTree.leafProb ρ ℓ := by rfl

/-- Leaf probabilities of a rank-one learning tree are nonnegative on positive semidefinite
states. -/
theorem leafProb_nonneg (𝒯 : RankOneStateLearningTree d V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (ℓ : Fin T → V) :
    0 ≤ 𝒯.leafProb ρ ℓ :=
  𝒯.toStateLearningTree.leafProb_nonneg hρ ℓ

/-- For any density matrix `ρ`, the leaf probabilities of `𝒯` sum to `1`. -/
theorem sum_leafProb_eq_one (𝒯 : RankOneStateLearningTree d V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∑ ℓ : Fin T → V, 𝒯.leafProb ρ ℓ = 1 :=
  𝒯.toStateLearningTree.sum_leafProb_eq_one hρ

/-- Product formula for the leaf probability of `𝒯` on state `ρ`. -/
theorem leafProb_eq_prod (𝒯 : RankOneStateLearningTree d V T) (ρ : Matrix d d ℂ)
    (ℓ : Fin T → V) :
    𝒯.leafProb ρ ℓ =
      ∏ t : Fin T,
        (𝒯.povm t (prefixTranscript ℓ t)).weight (ℓ t) *
          quadFormRe ρ ((𝒯.povm t (prefixTranscript ℓ t)).state (ℓ t)) := by
  rw [leafProb_def, StateLearningTree.leafProb_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [toStateLearningTree_povm, RankOnePOVM.toPOVM_prob_eq]

/-- Leaf probability of `𝒯` on the maximally mixed state `(Fintype.card d : ℝ)⁻¹ • 1`. -/
theorem leafProb_inv_card_smul_one (𝒯 : RankOneStateLearningTree d V T)
    (ℓ : Fin T → V) :
    𝒯.leafProb ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) ℓ =
      ∏ t : Fin T, (𝒯.povm t (prefixTranscript ℓ t)).weight (ℓ t) / Fintype.card d := by
  rw [leafProb_def, StateLearningTree.leafProb_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [toStateLearningTree_povm, RankOnePOVM.toPOVM_prob_inv_card_smul_one]

/-- Exact likelihood-ratio factorization of `𝒯.leafProb ρ ℓ` relative to the maximally mixed
state `(Fintype.card d : ℝ)⁻¹ • 1`. -/
theorem leafProb_eq_inv_card_smul_one_mul [Nonempty d] (𝒯 : RankOneStateLearningTree d V T)
    (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb ρ ℓ =
      𝒯.leafProb ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) ℓ *
        ∏ t : Fin T,
          ((Fintype.card d : ℝ) *
            quadFormRe ρ ((𝒯.povm t (prefixTranscript ℓ t)).state (ℓ t))) := by
  rw [leafProb_eq_prod, leafProb_inv_card_smul_one, ← Finset.prod_mul_distrib]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hd]

/-- Exact product expansion for a perturbed maximally mixed state
`(((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (α : ℂ) • P)`. -/
theorem leafProb_perturbation_eq [Nonempty d] (𝒯 : RankOneStateLearningTree d V T)
    (α : ℝ) (P : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb ((((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (α : ℂ) • P)) ℓ =
      𝒯.leafProb ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) ℓ *
        ∏ t : Fin T,
          (1 + α * quadFormRe P ((𝒯.povm t (prefixTranscript ℓ t)).state (ℓ t))) := by
  rw [leafProb_eq_inv_card_smul_one_mul]
  congr 1
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hsmul : ((((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (α : ℂ) • P)) =
      (Fintype.card d : ℝ)⁻¹ • ((1 : Matrix d d ℂ) + α • P) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  rw [hsmul, quadFormRe_smul_real, quadFormRe_add, quadFormRe_one,
    (𝒯.povm t (prefixTranscript ℓ t)).state_norm_sq, quadFormRe_smul_real,
    mul_inv_cancel_left₀ hd]

end RankOneStateLearningTree

end StateLearningTree

section ChannelLearningTree

/-- A `T`-round adaptive quantum channel-learning tree on `Matrix d d ℂ` with ancilla register `anc`
and outcome alphabet `V`. -/
structure ChannelLearningTree (d anc V : Type*) [Fintype d] [DecidableEq d]
    [Fintype anc] [DecidableEq anc] [Fintype V] (T : ℕ) where
  /-- Joint ancilla-system probe density matrix at round `t` given transcript prefix `h`. -/
  inputState : (t : Fin T) → (Fin t → V) → Matrix (anc × d) (anc × d) ℂ
  /-- Each probe state is a density matrix. -/
  inputState_isDensity : ∀ t h, (inputState t h).IsDensityMatrix
  /-- Joint ancilla-system POVM applied to the channel output at round `t` given prefix `h`. -/
  povm : (t : Fin T) → (Fin t → V) → POVM (anc × d) V ℂ

namespace ChannelLearningTree

variable {d anc V : Type*} [Fintype d] [DecidableEq d] [Fintype anc] [DecidableEq anc]
  [Fintype V] {T : ℕ}

/-- Probability of observing full outcome transcript `ℓ : Fin T → V` when querying channel `Φ`
adaptively along `𝒯`. -/
def leafProb (𝒯 : ChannelLearningTree d anc V T)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (ℓ : Fin T → V) : ℝ :=
  ∏ t : Fin T,
    (𝒯.povm t (prefixTranscript ℓ t)).prob
      (PaperLib.QuantumChannel.tensorId anc Φ (𝒯.inputState t (prefixTranscript ℓ t))) (ℓ t)

/-- Definitional expansion of `ChannelLearningTree.leafProb`. -/
theorem leafProb_def (𝒯 : ChannelLearningTree d anc V T)
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb Φ ℓ =
      ∏ t : Fin T,
        (𝒯.povm t (prefixTranscript ℓ t)).prob
          (PaperLib.QuantumChannel.tensorId anc Φ (𝒯.inputState t (prefixTranscript ℓ t)))
          (ℓ t) := by rfl

/-- Applying `PaperLib.QuantumChannel.tensorId anc Φ` to a node input state preserves
`IsDensityMatrix` whenever `Φ` is CPTP. -/
theorem isDensityMatrix_tensorId_inputState (𝒯 : ChannelLearningTree d anc V T)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : PaperLib.QuantumChannel.IsCPTP Φ)
    (t : Fin T) (h : Fin t → V) :
    (PaperLib.QuantumChannel.tensorId anc Φ (𝒯.inputState t h)).IsDensityMatrix :=
  (hΦ.tensorId anc).map_isDensityMatrix (𝒯.inputState_isDensity t h)

/-- Leaf transcript probabilities of a channel-learning tree are nonnegative for CPTP `Φ`. -/
theorem leafProb_nonneg (𝒯 : ChannelLearningTree d anc V T)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (ℓ : Fin T → V) :
    0 ≤ 𝒯.leafProb Φ ℓ :=
  Finset.prod_nonneg fun t _ ↦
    (𝒯.povm t (prefixTranscript ℓ t)).prob_nonneg
      (𝒯.isDensityMatrix_tensorId_inputState hΦ t (prefixTranscript ℓ t)).posSemidef (ℓ t)

/-- For any CPTP channel `Φ`, the leaf probabilities of `𝒯` sum to `1`. -/
theorem sum_leafProb_eq_one (𝒯 : ChannelLearningTree d anc V T)
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) :
    ∑ ℓ : Fin T → V, 𝒯.leafProb Φ ℓ = 1 :=
  sum_prod_povm_prob_state_eq_one T 𝒯.povm
    (fun t h ↦ PaperLib.QuantumChannel.tensorId anc Φ (𝒯.inputState t h))
    (fun t h ↦ 𝒯.isDensityMatrix_tensorId_inputState hΦ t h)

end ChannelLearningTree

end ChannelLearningTree

section BoundedMemoryTree

/-- A `T`-round adaptive learning tree with bounded quantum memory register `dM`:
at round `t` given transcript prefix `h`, the learner interacts a fresh copy of `ρ` with the
current memory state via joint Kraus operators `kraus t h s` and traces out the system `d`. -/
structure BoundedMemoryTree (d dM V : Type*) [Fintype d] [DecidableEq d]
    [Fintype dM] [DecidableEq dM] [Fintype V] (T : ℕ) where
  /-- Initial density matrix of the quantum memory register. -/
  initMem : Matrix dM dM ℂ
  /-- The initial memory state is a density matrix. -/
  initMem_isDensity : initMem.IsDensityMatrix
  /-- Outcome-indexed joint system-memory Kraus operators at round `t` given prefix `h`. -/
  kraus : (t : Fin T) → (Fin t → V) → V → Matrix (d × dM) (d × dM) ℂ
  /-- Kraus completeness `∑ s, K_{t,h,s}ᴴ * K_{t,h,s} = 1` at every node `(t, h)`. -/
  kraus_complete : ∀ t h, ∑ s : V, (kraus t h s)ᴴ * kraus t h s = 1

namespace BoundedMemoryTree

section MemStep

variable {d dM V : Type*} [Fintype d] [Fintype dM] [Fintype V]

/-- Single-step unnormalized memory update `Tr_d(M * (ρ ⊗ₖ mem) * Mᴴ)` on `Matrix dM dM ℂ`. -/
def memStep (M : Matrix (d × dM) (d × dM) ℂ) (ρ : Matrix d d ℂ) (mem : Matrix dM dM ℂ) :
    Matrix dM dM ℂ :=
  Matrix.partialTraceLeft (M * (ρ ⊗ₖ mem) * Mᴴ)

/-- Definitional expansion of `BoundedMemoryTree.memStep`. -/
theorem memStep_def (M : Matrix (d × dM) (d × dM) ℂ) (ρ : Matrix d d ℂ) (mem : Matrix dM dM ℂ) :
    memStep M ρ mem = Matrix.partialTraceLeft (M * (ρ ⊗ₖ mem) * Mᴴ) := by rfl

/-- `BoundedMemoryTree.memStep` preserves positive semidefiniteness. -/
theorem memStep_posSemidef (M : Matrix (d × dM) (d × dM) ℂ) {ρ : Matrix d d ℂ}
    {mem : Matrix dM dM ℂ} (hρ : ρ.PosSemidef) (hmem : mem.PosSemidef) :
    (memStep M ρ mem).PosSemidef :=
  ((hρ.kronecker hmem).mul_mul_conjTranspose_same M).partialTraceLeft

/-- Summing `Tr(memStep (K s) ρ mem)` over a complete Kraus family gives `ρ.trace * mem.trace`. -/
theorem sum_trace_memStep [DecidableEq d] [DecidableEq dM]
    (K : V → Matrix (d × dM) (d × dM) ℂ)
    (hK : ∑ s : V, (K s)ᴴ * K s = 1) (ρ : Matrix d d ℂ) (mem : Matrix dM dM ℂ) :
    ∑ s : V, (memStep (K s) ρ mem).trace = ρ.trace * mem.trace := by
  have hsingle : ∀ s : V,
      (memStep (K s) ρ mem).trace = (((K s)ᴴ * K s) * (ρ ⊗ₖ mem)).trace := by
    intro s
    rw [memStep_def, Matrix.trace_partialTraceLeft,
      Matrix.trace_mul_comm (K s * (ρ ⊗ₖ mem)) (K s)ᴴ, ← Matrix.mul_assoc]
  simp_rw [hsingle, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul,
    Matrix.trace_kronecker]

end MemStep

variable {d dM V : Type*} [Fintype d] [DecidableEq d] [Fintype dM] [DecidableEq dM]
  [Fintype V] {T : ℕ}

/-- Unnormalized memory state at depth `t ≤ T` along transcript `ℓ : Fin T → V`. -/
def nodeState (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    (t : ℕ) → t ≤ T → Matrix dM dM ℂ
  | 0, _ => 𝒯.initMem
  | t + 1, ht =>
      have ht' : t < T := Nat.lt_of_succ_le ht
      memStep (𝒯.kraus ⟨t, ht'⟩ (prefixTranscript ℓ ⟨t, ht'⟩) (ℓ ⟨t, ht'⟩)) ρ
        (𝒯.nodeState ρ ℓ t (Nat.le_of_lt ht'))

/-- At depth `0`, `nodeState` equals `𝒯.initMem`. -/
@[simp]
theorem nodeState_zero (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ)
    (ℓ : Fin T → V) (h0 : 0 ≤ T) :
    𝒯.nodeState ρ ℓ 0 h0 = 𝒯.initMem := by rfl

/-- Recursive step equation for `nodeState` at depth `t + 1 ≤ T`. -/
@[simp]
theorem nodeState_succ (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ)
    (ℓ : Fin T → V) (t : ℕ) (ht : t + 1 ≤ T) :
    𝒯.nodeState ρ ℓ (t + 1) ht =
      memStep
        (𝒯.kraus ⟨t, Nat.lt_of_succ_le ht⟩ (prefixTranscript ℓ ⟨t, Nat.lt_of_succ_le ht⟩)
          (ℓ ⟨t, Nat.lt_of_succ_le ht⟩))
        ρ (𝒯.nodeState ρ ℓ t (Nat.le_of_lt (Nat.lt_of_succ_le ht))) := by rfl

/-- Unnormalized memory state at the leaf corresponding to full transcript `ℓ : Fin T → V`. -/
def leafState (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    Matrix dM dM ℂ :=
  𝒯.nodeState ρ ℓ T le_rfl

/-- Definitional expansion of `BoundedMemoryTree.leafState`. -/
theorem leafState_def (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafState ρ ℓ = 𝒯.nodeState ρ ℓ T le_rfl := by rfl

/-- Outcome probability `Re Tr(leafState 𝒯 ρ ℓ)` of full transcript `ℓ` under `𝒯`. -/
def leafProb (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) : ℝ :=
  Complex.re (𝒯.leafState ρ ℓ).trace

/-- Definitional expansion of `BoundedMemoryTree.leafProb`. -/
theorem leafProb_def (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ) (ℓ : Fin T → V) :
    𝒯.leafProb ρ ℓ = Complex.re (𝒯.leafState ρ ℓ).trace := by rfl

/-- Every intermediate node memory state `𝒯.nodeState ρ ℓ t ht` is positive semidefinite
whenever `ρ` is positive semidefinite. -/
theorem nodeState_posSemidef (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (ℓ : Fin T → V) :
    ∀ (t : ℕ) (ht : t ≤ T), (𝒯.nodeState ρ ℓ t ht).PosSemidef
  | 0, _ => 𝒯.initMem_isDensity.posSemidef
  | t + 1, ht =>
      memStep_posSemidef _ hρ (𝒯.nodeState_posSemidef hρ ℓ t (Nat.le_of_lt (Nat.lt_of_succ_le ht)))

/-- Every leaf memory state `𝒯.leafState ρ ℓ` is positive semidefinite for `ρ.PosSemidef`. -/
theorem leafState_posSemidef (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (ℓ : Fin T → V) :
    (𝒯.leafState ρ ℓ).PosSemidef :=
  𝒯.nodeState_posSemidef hρ ℓ T le_rfl

/-- Leaf transcript probabilities of a bounded-memory tree are nonnegative for `ρ.PosSemidef`. -/
theorem leafProb_nonneg (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (ℓ : Fin T → V) :
    0 ≤ 𝒯.leafProb ρ ℓ :=
  (Complex.nonneg_iff.mp (𝒯.leafState_posSemidef hρ ℓ).trace_nonneg).1

private lemma nodeState_congr (𝒯 : BoundedMemoryTree d dM V T) (ρ : Matrix d d ℂ)
    {ℓ₁ ℓ₂ : Fin T → V} :
    ∀ (k : ℕ) (hk : k ≤ T), (∀ i : Fin T, i.1 < k → ℓ₁ i = ℓ₂ i) →
      𝒯.nodeState ρ ℓ₁ k hk = 𝒯.nodeState ρ ℓ₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
      have hk' : k < T := Nat.lt_of_succ_le hk
      have hp : prefixTranscript ℓ₁ ⟨k, hk'⟩ = prefixTranscript ℓ₂ ⟨k, hk'⟩ := by
        ext i
        exact h ⟨i.1, Nat.lt_trans i.2 hk'⟩ (Nat.lt_succ_of_lt i.2)
      have hs : ℓ₁ ⟨k, hk'⟩ = ℓ₂ ⟨k, hk'⟩ := h ⟨k, hk'⟩ (Nat.lt_succ_self k)
      have ih := nodeState_congr 𝒯 ρ k (Nat.le_of_lt hk') fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      simp only [nodeState_succ]
      rw [hp, hs, ih]

private lemma nonempty_outcome_of_pos (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hT : 0 < T) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  have hcomp := 𝒯.kraus_complete ⟨0, hT⟩ Fin.elim0
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hcomp
  have htr : (0 : Matrix (d × dM) (d × dM) ℂ).trace =
      (1 : Matrix (d × dM) (d × dM) ℂ).trace := congrArg Matrix.trace hcomp
  simp only [Matrix.trace_zero, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul,
    zero_eq_mul, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at htr
  have := hρ.nonempty
  have := 𝒯.initMem_isDensity.nonempty
  rcases htr with hd | hdM
  · exact not_isEmpty_of_nonempty d hd
  · exact not_isEmpty_of_nonempty dM hdM

private theorem sum_trace_nodeState (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ∑ ℓ : Fin T → V, (𝒯.nodeState ρ ℓ t ht).trace =
        (Fintype.card V : ℂ) ^ (T - t) * (ρ.trace ^ t * 𝒯.initMem.trace)
  | 0, _ => by
      simp [Fintype.card_fin]
  | t + 1, ht => by
      have ht' : t < T := Nat.lt_of_succ_le ht
      have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le t) ht'
      have : Nonempty V := nonempty_outcome_of_pos 𝒯 hρ hT
      let s₀ : V := Classical.arbitrary V
      let t₀ : Fin T := ⟨t, ht'⟩
      let e := (Equiv.piSplitAt t₀ (fun _ : Fin T ↦ V)).symm
      rw [← e.sum_comp (fun ℓ : Fin T → V ↦ (𝒯.nodeState ρ ℓ (t + 1) ht).trace),
        Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ ℓ' : {i : Fin T // i ≠ t₀} → V,
          (∑ s : V, (𝒯.nodeState ρ (e (s, ℓ')) (t + 1) ht).trace) =
          ρ.trace * (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace := by
        intro ℓ'
        let ℓ₀ : Fin T → V := e (s₀, ℓ')
        have hagree : ∀ (s : V) (i : Fin T), i.1 < t → e (s, ℓ') i = ℓ₀ i := by
          intro s i hi
          have hne : i ≠ t₀ := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
          simp [e, ℓ₀, Equiv.piSplitAt, hne]
        have hterm : ∀ s : V,
            (𝒯.nodeState ρ (e (s, ℓ')) (t + 1) ht).trace =
              (memStep (𝒯.kraus t₀ (prefixTranscript ℓ₀ t₀) s) ρ
                (𝒯.nodeState ρ ℓ₀ t (Nat.le_of_lt ht'))).trace := by
          intro s
          rw [nodeState_succ]
          have hp : prefixTranscript (e (s, ℓ')) t₀ = prefixTranscript ℓ₀ t₀ := by
            ext i
            exact hagree s ⟨i.1, Nat.lt_trans i.2 ht'⟩ i.2
          have hself : e (s, ℓ') t₀ = s := by
            simp [e, Equiv.piSplitAt]
          have hnode : 𝒯.nodeState ρ (e (s, ℓ')) t (Nat.le_of_lt ht') =
              𝒯.nodeState ρ ℓ₀ t (Nat.le_of_lt ht') :=
            nodeState_congr 𝒯 ρ t (Nat.le_of_lt ht') (hagree s)
          change (memStep (𝒯.kraus t₀ (prefixTranscript (e (s, ℓ')) t₀) (e (s, ℓ') t₀)) ρ
              (𝒯.nodeState ρ (e (s, ℓ')) t (Nat.le_of_lt ht'))).trace = _
          rw [hp, hself, hnode]
        simp_rw [hterm]
        exact sum_trace_memStep (𝒯.kraus t₀ (prefixTranscript ℓ₀ t₀))
          (𝒯.kraus_complete t₀ (prefixTranscript ℓ₀ t₀)) ρ
          (𝒯.nodeState ρ ℓ₀ t (Nat.le_of_lt ht'))
      simp_rw [hinner, ← Finset.mul_sum]
      have hcard : (Fintype.card V : ℂ) *
          ∑ ℓ' : {i : Fin T // i ≠ t₀} → V,
            (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace =
          ∑ ℓ : Fin T → V, (𝒯.nodeState ρ ℓ t (Nat.le_of_lt ht')).trace := by
        have hconst : (Fintype.card V : ℂ) *
            ∑ ℓ' : {i : Fin T // i ≠ t₀} → V,
              (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace =
            ∑ _s : V, ∑ ℓ' : {i : Fin T // i ≠ t₀} → V,
              (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hre : ∀ (s : V) (ℓ' : {i : Fin T // i ≠ t₀} → V),
            (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace =
            (𝒯.nodeState ρ (e (s, ℓ')) t (Nat.le_of_lt ht')).trace := by
          intro s ℓ'
          congr 1
          refine nodeState_congr 𝒯 ρ t (Nat.le_of_lt ht') fun i hi ↦ ?_
          have hne : i ≠ t₀ := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
          simp only [e, Equiv.piSplitAt, Equiv.coe_fn_symm_mk]
          split_ifs with h
          · exact absurd h hne
          · rfl
        rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ hre s ℓ']
        rw [← Fintype.sum_prod_type
          (f := fun p : V × ({i : Fin T // i ≠ t₀} → V) ↦
            (𝒯.nodeState ρ (e p) t (Nat.le_of_lt ht')).trace)]
        exact e.sum_comp (fun ℓ : Fin T → V ↦ (𝒯.nodeState ρ ℓ t (Nat.le_of_lt ht')).trace)
      have hV : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum_t := sum_trace_nodeState 𝒯 hρ t (Nat.le_of_lt ht')
      rw [← hcard] at hsum_t
      have hdiv : ∑ ℓ' : {i : Fin T // i ≠ t₀} → V,
          (𝒯.nodeState ρ (e (s₀, ℓ')) t (Nat.le_of_lt ht')).trace =
          (Fintype.card V : ℂ) ^ (T - (t + 1)) * (ρ.trace ^ t * 𝒯.initMem.trace) := by
        have hpow : T - t = (T - (t + 1)) + 1 := by omega
        rw [hpow, pow_succ', mul_assoc] at hsum_t
        exact mul_left_cancel₀ hV hsum_t
      rw [hdiv, pow_succ']
      ring

/-- For any density matrix `ρ`, the leaf probabilities of a bounded-memory tree sum to `1`. -/
theorem sum_leafProb_eq_one (𝒯 : BoundedMemoryTree d dM V T) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∑ ℓ : Fin T → V, 𝒯.leafProb ρ ℓ = 1 := by
  have htr : ∑ ℓ : Fin T → V, (𝒯.nodeState ρ ℓ T le_rfl).trace = 1 := by
    rw [sum_trace_nodeState 𝒯 hρ T le_rfl]
    simp [hρ.trace, 𝒯.initMem_isDensity.trace]
  simp only [leafProb_def, leafState_def]
  rw [← Complex.re_sum, htr, Complex.one_re]

end BoundedMemoryTree

end BoundedMemoryTree

end POVM

section Witnesses

private lemma indicator_norm_sq {d : Type*} [Fintype d] [DecidableEq d] (s : d) :
    ∑ i : d, ‖(if i = s then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single s]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private lemma pureDensity_indicator_eq_ketbra {d : Type*} [DecidableEq d] (s : d) :
    pureDensity (fun i : d ↦ if i = s then (1 : ℂ) else 0) = ketbra s := by
  ext i j
  by_cases hi : i = s <;> by_cases hj : j = s <;>
    simp [pureDensity_apply, ketbra_apply, hi, hj, Ne.symm]

/-- Canonical computational-basis rank-one POVM on `Matrix d d ℂ`. -/
def computationalBasisRankOnePOVM (d : Type*) [Fintype d] [DecidableEq d] :
    RankOnePOVM d d where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  state s i := if i = s then 1 else 0
  state_norm_sq s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  complete := by
    simp_rw [Complex.ofReal_one, one_smul, pureDensity_indicator_eq_ketbra]
    exact sum_ketbra_eq_one

/-- Positive witness: there exists a nontrivial `RankOnePOVM (Fin 2) (Fin 2)`. -/
theorem exists_rankOnePOVM_fin_two :
    ∃ M : RankOnePOVM (Fin 2) (Fin 2),
      M.toPOVM 0 ≠ M.toPOVM 1 ∧
      M.toPOVM.prob (pureDensity (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) 0 = 1 := by
  refine ⟨computationalBasisRankOnePOVM (Fin 2), ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [computationalBasisRankOnePOVM, pureDensity_apply] at h00
  · rw [RankOnePOVM.toPOVM_prob_eq]
    simp [computationalBasisRankOnePOVM, dotProduct, Matrix.mulVec]

/-- Negative witness: `PaperLib.Matrix.pureDensity (0 : Fin 2 → ℂ)` is not a density matrix. -/
theorem not_isDensityMatrix_pureDensity_zero :
    ¬ (pureDensity (0 : Fin 2 → ℂ)).IsDensityMatrix := by
  intro h
  have htr := h.trace
  rw [trace_pureDensity] at htr
  simp at htr

namespace POVM

/-- Positive witness: there exists a depth-`1` `RankOneStateLearningTree (Fin 2) (Fin 2) 1`
with unit leaf probability on `|0⟩⟨0|` and normalized leaf probabilities on `I₂ / 2`. -/
theorem exists_rankOneStateLearningTree_fin_two :
    ∃ 𝒯 : RankOneStateLearningTree (Fin 2) (Fin 2) 1,
      𝒯.leafProb (pureDensity (fun i : Fin 2 ↦ if i = 0 then 1 else 0)) (fun _ ↦ 0) = 1 ∧
      ∑ ℓ : Fin 1 → Fin 2, 𝒯.leafProb ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ℓ = 1 := by
  refine ⟨⟨fun _ _ ↦ computationalBasisRankOnePOVM (Fin 2)⟩, ?_, ?_⟩
  · rw [RankOneStateLearningTree.leafProb_eq_prod]
    simp [computationalBasisRankOnePOVM, dotProduct, Matrix.mulVec]
  · have hmix : ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix :=
      isDensityMatrix_inv_card_smul_one
    rw [Fintype.card_fin] at hmix
    exact RankOneStateLearningTree.sum_leafProb_eq_one _ hmix

/-- Positive witness: there exists a depth-`1` `ChannelLearningTree (Fin 2) (Fin 1) (Fin 2) 1`
whose leaf probabilities on `LinearMap.id` sum to `1` and attain `1` on outcome `0`. -/
theorem exists_channelLearningTree_fin_two :
    ∃ 𝒯 : ChannelLearningTree (Fin 2) (Fin 1) (Fin 2) 1,
      ∑ ℓ : Fin 1 → Fin 2, 𝒯.leafProb LinearMap.id ℓ = 1 ∧
      𝒯.leafProb LinearMap.id (fun _ ↦ 0) = 1 := by
  let ψ : Fin 1 × Fin 2 → ℂ := fun i ↦ if i = (0, 0) then 1 else 0
  let M : POVM (Fin 1 × Fin 2) (Fin 2) ℂ :=
    { op := fun s ↦ ketbra (0, s)
      posSemidef := fun s ↦ posSemidef_ketbra (0, s)
      sum_eq_one := by
        ext ⟨a, b⟩ ⟨c, d⟩
        fin_cases a; fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ketbra_apply] }
  let 𝒯 : ChannelLearningTree (Fin 2) (Fin 1) (Fin 2) 1 :=
    { inputState := fun _ _ ↦ pureDensity ψ
      inputState_isDensity := fun _ _ ↦ isDensityMatrix_pureDensity (indicator_norm_sq (0, 0))
      povm := fun _ _ ↦ M }
  refine ⟨𝒯, 𝒯.sum_leafProb_eq_one PaperLib.QuantumChannel.isCPTP_id, ?_⟩
  simp [𝒯, M, ChannelLearningTree.leafProb_def, PaperLib.QuantumChannel.tensorId_id,
    POVM.prob_def, pureDensity_indicator_eq_ketbra, ψ]

/-- Positive witness: there exists a depth-`1` `BoundedMemoryTree (Fin 2) (Fin 2) (Fin 2) 1`
whose leaf probabilities on `|0⟩⟨0|` sum to `1` and attain `1` on outcome `0`. -/
theorem exists_boundedMemoryTree_fin_two :
    ∃ 𝒯 : BoundedMemoryTree (Fin 2) (Fin 2) (Fin 2) 1,
      ∑ ℓ : Fin 1 → Fin 2, 𝒯.leafProb (ketbra (0 : Fin 2)) ℓ = 1 ∧
      𝒯.leafProb (ketbra (0 : Fin 2)) (fun _ ↦ 0) = 1 := by
  let K : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun s ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ketbra s
  have hK : ∑ s : Fin 2, (K s)ᴴ * K s = 1 := by
    have hsq : ∀ s : Fin 2, (K s)ᴴ * K s = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ketbra s := by
      intro s
      simp [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp_rw [hsq]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [ketbra_apply]
  let 𝒯 : BoundedMemoryTree (Fin 2) (Fin 2) (Fin 2) 1 :=
    { initMem := ketbra (0 : Fin 2)
      initMem_isDensity := isDensityMatrix_ketbra 0
      kraus := fun _ _ s ↦ K s
      kraus_complete := fun _ _ ↦ hK }
  refine ⟨𝒯, 𝒯.sum_leafProb_eq_one (isDensityMatrix_ketbra 0), ?_⟩
  simp only [𝒯, BoundedMemoryTree.leafProb_def, BoundedMemoryTree.leafState_def,
    BoundedMemoryTree.nodeState, BoundedMemoryTree.memStep_def, K]
  have hprod : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ketbra (0 : Fin 2)) *
      (ketbra (0 : Fin 2) ⊗ₖ ketbra (0 : Fin 2)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ketbra (0 : Fin 2))ᴴ =
      ketbra (0 : Fin 2) ⊗ₖ ketbra (0 : Fin 2) := by
    simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hprod, Matrix.partialTraceLeft_kronecker, trace_ketbra, one_smul, trace_ketbra,
    Complex.one_re]

end POVM

end Witnesses

end PaperLib.Matrix
