module

public import PaperLib.Statistics.LowDegree.Continuous
public import PaperLib.Statistics.HypothesisTesting.ChiSquaredBound
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Continuous Low-Degree Computational Hypothesis for Hypothesis Testing

This module formalizes randomized time-bounded and polynomial-time detectors on quantized
continuous inputs `ι n → ℝ` together with the continuous Low-Degree Hypothesis
`Statistics.ContinuousLowDegreeConjectureFor`.

## Main definitions

- `Statistics.clampQuantizeReal`, `Statistics.encodeIntBits`, `Statistics.dyadicClampedEncode`,
  `Statistics.continuousInputEncode`: measurable coordinatewise clamped dyadic quantization and
  prefix-free binary tape encoding of `(dim, quantizedVec, coins)`.
- `Statistics.continuousDetectorAcceptProb`: randomized `TM2` acceptance probability on `ι → ℝ`.
- `Statistics.HasTimeBoundedStrongDetector`, `Statistics.HasTimeBoundedWeakDetector`,
  `Statistics.HasPolyTimeStrongDetector`, `Statistics.HasPolyTimeWeakDetector`: time-bounded and
  polynomial-time strong/weak hypothesis testers on `ι n → ℝ`.
- `Statistics.IsSuperLogDegree`, `Statistics.RequiresExpTildeRuntimeStrong`,
  `Statistics.RequiresExpTildeRuntimeWeak`, `Statistics.ContinuousLowDegreeConjectureFor`:
  the continuous low-degree computational hardness hypothesis relating
  $\chi^2_{\le D}(P_n \Vert Q_n)$ at $D = \omega(\log N)$ to runtime $\exp(\tilde{\Omega}(D))$.

## Main results

- `Statistics.HasPolyTimeStrongDetector.hasTimeBoundedStrongDetector`,
  `Statistics.HasPolyTimeStrongDetector.strongDetection`.
- `Statistics.HasPolyTimeWeakDetector.hasTimeBoundedWeakDetector`,
  `Statistics.HasPolyTimeWeakDetector.weakDetection`.
- `Statistics.not_hasPolyTimeStrongDetector_self`,
  `Statistics.not_hasPolyTimeWeakDetector_self`,
  `Statistics.continuousLowDegreeConjectureFor_self`.
-/

public section

open scoped BigOperators Finset NNReal Nat ENNReal
open MeasureTheory Filter Topology

namespace Statistics

section ContinuousLowDegreeHypothesis

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico, exists_prop]
    constructor
    · intro hx
      refine ⟨Int.floor x, hx, Int.floor_le x, ?_⟩
      exact_mod_cast Int.lt_floor_add_one x
    · rintro ⟨z, hz, h1, h2⟩
      have hfz : Int.floor x = z := Int.floor_eq_iff.mpr ⟨h1, by exact_mod_cast h2⟩
      rwa [hfz]
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

private lemma measurable_pi_fin_int {d : ℕ} {β : Type*} [MeasurableSpace β]
    (f : (Fin d → ℤ) → β) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ v ∈ f ⁻¹' s, ({v} : Set (Fin d → ℤ)) := by
    ext v; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
  have hv : ({v} : Set (Fin d → ℤ)) = Set.univ.pi fun j ↦ {v j} := by
    ext w; simp [funext_iff]
  rw [hv]
  exact MeasurableSet.univ_pi fun j ↦ MeasurableSet.singleton (v j)

/-- Coordinatewise clamped dyadic integer quantization at integer bits `intBits` and fractional
bits `fracBits`: `clamp(⌊r · 2^fracBits⌋, -2^(intBits+fracBits), 2^(intBits+fracBits))`. -/
noncomputable def clampQuantizeReal (intBits fracBits : ℕ) (r : ℝ) : ℤ :=
  max (-((2 : ℤ) ^ (intBits + fracBits)))
    (min ((2 : ℤ) ^ (intBits + fracBits)) (Int.floor (r * (2 : ℝ) ^ fracBits)))

/-- Definitional unfolding of `Statistics.clampQuantizeReal`. -/
lemma clampQuantizeReal_def (intBits fracBits : ℕ) (r : ℝ) :
    clampQuantizeReal intBits fracBits r =
      max (-((2 : ℤ) ^ (intBits + fracBits)))
        (min ((2 : ℤ) ^ (intBits + fracBits)) (Int.floor (r * (2 : ℝ) ^ fracBits))) := by
  unfold clampQuantizeReal; rfl

private lemma measurable_clampQuantizeReal (intBits fracBits : ℕ) :
    Measurable (clampQuantizeReal intBits fracBits) := by
  have hfn : clampQuantizeReal intBits fracBits = fun r : ℝ ↦
      max (-((2 : ℤ) ^ (intBits + fracBits)))
        (min ((2 : ℤ) ^ (intBits + fracBits)) (Int.floor (r * (2 : ℝ) ^ fracBits))) := by
    ext r; exact clampQuantizeReal_def intBits fracBits r
  rw [hfn]
  exact measurable_const.max
    (measurable_const.min (measurable_int_floor.comp (measurable_id.mul_const _)))

/-- Clamped dyadic quantization satisfies
`(clampQuantizeReal intBits fracBits r).natAbs ≤ 2 ^ (intBits + fracBits)`. -/
theorem natAbs_clampQuantizeReal_le (intBits fracBits : ℕ) (r : ℝ) :
    (clampQuantizeReal intBits fracBits r).natAbs ≤ 2 ^ (intBits + fracBits) := by
  rw [clampQuantizeReal_def]
  set b : ℤ := (2 : ℤ) ^ (intBits + fracBits)
  have hb : 0 ≤ b := by positivity
  have hle : max (-b) (min b (Int.floor (r * (2 : ℝ) ^ fracBits))) ≤ b :=
    max_le (by linarith) (min_le_left _ _)
  have hge : -b ≤ max (-b) (min b (Int.floor (r * (2 : ℝ) ^ fracBits))) := le_max_left _ _
  have habs : |max (-b) (min b (Int.floor (r * (2 : ℝ) ^ fracBits)))| ≤ b := abs_le.mpr ⟨hge, hle⟩
  zify
  simpa [b] using habs

/-- Binary sign-magnitude encoding of an integer `z : ℤ` into `List Bool`. -/
def encodeIntBits (z : ℤ) : List Bool :=
  decide (z < 0) :: Computability.encodeBinaryNat z.natAbs

/-- Definitional unfolding of `Statistics.encodeIntBits`. -/
lemma encodeIntBits_def (z : ℤ) :
    encodeIntBits z = decide (z < 0) :: Computability.encodeBinaryNat z.natAbs := by
  unfold encodeIntBits; rfl

/-- Injectivity of the binary sign-magnitude integer encoding `encodeIntBits`. -/
theorem encodeIntBits_injective : Function.Injective encodeIntBits := by
  intro z₁ z₂ h
  rw [encodeIntBits_def, encodeIntBits_def] at h
  have hsign : decide (z₁ < 0) = decide (z₂ < 0) := (List.cons.inj h).1
  have habs : z₁.natAbs = z₂.natAbs :=
    Computability.encodeBinaryNat_injective (List.cons.inj h).2
  have hlt : z₁ < 0 ↔ z₂ < 0 := by simpa using congrArg (· = true) hsign
  omega

/-- Bit-length bound `(encodeIntBits z).length ≤ k + 2` whenever `z.natAbs ≤ 2 ^ k`. -/
theorem length_encodeIntBits_le {z : ℤ} {k : ℕ} (hz : z.natAbs ≤ 2 ^ k) :
    (encodeIntBits z).length ≤ k + 2 := by
  rw [encodeIntBits_def, List.length_cons]
  have h1 := Computability.length_encodeBinaryNat_le z.natAbs
  have hlog : Nat.log 2 z.natAbs ≤ k := by
    calc Nat.log 2 z.natAbs ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right hz
      _ = k := Nat.log_pow (by norm_num) k
  omega

private def dyadicEncodeInts {d : ℕ} (v : Fin d → ℤ) : List Bool :=
  Computability.encodeBitChunks (List.ofFn fun j ↦ encodeIntBits (v j))

/-- Fixed-width-clamped binary encoding of a vector `x : ι → ℝ` ordered along
`e : ι ≃ Fin (Fintype.card ι)`. -/
noncomputable def dyadicClampedEncode {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits : ℕ) (x : ι → ℝ) : List Bool :=
  dyadicEncodeInts (fun j ↦ clampQuantizeReal intBits fracBits (x (e.symm j)))

/-- Definitional unfolding of `Statistics.dyadicClampedEncode`. -/
lemma dyadicClampedEncode_def {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits : ℕ) (x : ι → ℝ) :
    dyadicClampedEncode e intBits fracBits x =
      Computability.encodeBitChunks
        (List.ofFn fun j ↦
          encodeIntBits (clampQuantizeReal intBits fracBits (x (e.symm j)))) := by
  unfold dyadicClampedEncode dyadicEncodeInts; rfl

/-- Bit-length upper bound for the chunked clamped vector encoding `dyadicClampedEncode`. -/
theorem dyadicClampedEncode_length_le {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits : ℕ) (x : ι → ℝ) :
    (dyadicClampedEncode e intBits fracBits x).length ≤
      2 * (Fintype.card ι * (intBits + fracBits + 2)) + 2 * Fintype.card ι := by
  rw [dyadicClampedEncode_def]
  set L : List (List Bool) :=
    List.ofFn fun j ↦ encodeIntBits (clampQuantizeReal intBits fracBits (x (e.symm j)))
  have h1 := Computability.length_encodeBitChunks_le L
  have hLlen : L.length = Fintype.card ι := List.length_ofFn
  have hsum : (L.map List.length).sum ≤ Fintype.card ι * (intBits + fracBits + 2) := by
    have hmem : ∀ len ∈ L.map List.length, len ≤ intBits + fracBits + 2 := by
      intro len hlen
      rw [List.mem_map] at hlen
      rcases hlen with ⟨bs, hbs, rfl⟩
      rw [List.mem_ofFn] at hbs
      rcases hbs with ⟨j, rfl⟩
      exact length_encodeIntBits_le (natAbs_clampQuantizeReal_le intBits fracBits _)
    calc (L.map List.length).sum ≤ (L.map List.length).length * (intBits + fracBits + 2) :=
          List.sum_le_length_nsmul _ _ (fun _ h ↦ hmem _ h)
      _ = Fintype.card ι * (intBits + fracBits + 2) := by rw [List.length_map, hLlen]
  rw [hLlen] at h1
  omega

/-- Measurability of any function composed with `dyadicClampedEncode`. -/
theorem measurable_comp_dyadicClampedEncode {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (intBits fracBits : ℕ)
    {β : Type*} [MeasurableSpace β] (f : List Bool → β) :
    Measurable (fun x : ι → ℝ ↦ f (dyadicClampedEncode e intBits fracBits x)) := by
  have hcomp : (fun x : ι → ℝ ↦ f (dyadicClampedEncode e intBits fracBits x)) =
      (fun v : Fin (Fintype.card ι) → ℤ ↦ f (dyadicEncodeInts v)) ∘
        (fun x : ι → ℝ ↦ fun j ↦ clampQuantizeReal intBits fracBits (x (e.symm j))) := by
    ext x
    simp [dyadicClampedEncode_def, dyadicEncodeInts]
  rw [hcomp]
  refine (measurable_pi_fin_int _).comp ?_
  exact measurable_pi_iff.mpr fun j ↦
    (measurable_clampQuantizeReal intBits fracBits).comp (measurable_pi_apply (e.symm j))

/-- Canonical tape encoding for `(dim, quantizedVec, coins)`. -/
def continuousInputEncode : (ℕ × List Bool) × List Bool → List ((Bool ⊕ Bool) ⊕ Bool) :=
  Computability.encodeProdList
    (Computability.encodeProdList Computability.encodeBinaryNat (id : List Bool → List Bool))
    (id : List Bool → List Bool)

/-- Definitional unfolding of `Statistics.continuousInputEncode`. -/
lemma continuousInputEncode_def (p : (ℕ × List Bool) × List Bool) :
    continuousInputEncode p =
      Computability.encodeProdList
        (Computability.encodeProdList Computability.encodeBinaryNat (id : List Bool → List Bool))
        (id : List Bool → List Bool) p := by
  unfold continuousInputEncode; rfl

/-- Exact encoded bit-length of `continuousInputEncode ((d, vec), coins)`. -/
@[simp]
lemma length_continuousInputEncode (d : ℕ) (vec coins : List Bool) :
    (continuousInputEncode ((d, vec), coins)).length =
      (Computability.encodeBinaryNat d).length + vec.length + coins.length := by
  rw [continuousInputEncode_def]
  simp [add_assoc]

/-- Acceptance probability of a randomized Boolean `TM2` test `V` on quantized input
`x : ι → ℝ` using `coins` uniform random coin flips. -/
noncomputable def continuousDetectorAcceptProb {ι : Type*} [Fintype ι]
    (V : (ℕ × List Bool) × List Bool → Bool) (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits coins : ℕ) (x : ι → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin coins → Bool)).filter
    fun c ↦ V ((Fintype.card ι, dyadicClampedEncode e intBits fracBits x),
      List.ofFn c) = true).card : ℝ) / (2 : ℝ) ^ coins

/-- Definitional unfolding of `Statistics.continuousDetectorAcceptProb`. -/
lemma continuousDetectorAcceptProb_def {ι : Type*} [Fintype ι]
    (V : (ℕ × List Bool) × List Bool → Bool) (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits coins : ℕ) (x : ι → ℝ) :
    continuousDetectorAcceptProb V e intBits fracBits coins x =
      (((Finset.univ : Finset (Fin coins → Bool)).filter
        fun c ↦ V ((Fintype.card ι, dyadicClampedEncode e intBits fracBits x),
          List.ofFn c) = true).card : ℝ) / (2 : ℝ) ^ coins := by
  unfold continuousDetectorAcceptProb; rfl

/-- Nonnegativity of `Statistics.continuousDetectorAcceptProb`. -/
theorem continuousDetectorAcceptProb_nonneg {ι : Type*} [Fintype ι]
    (V : (ℕ × List Bool) × List Bool → Bool) (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits coins : ℕ) (x : ι → ℝ) :
    0 ≤ continuousDetectorAcceptProb V e intBits fracBits coins x := by
  rw [continuousDetectorAcceptProb_def]
  positivity

/-- Upper bound `≤ 1` for `Statistics.continuousDetectorAcceptProb`. -/
theorem continuousDetectorAcceptProb_le_one {ι : Type*} [Fintype ι]
    (V : (ℕ × List Bool) × List Bool → Bool) (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits coins : ℕ) (x : ι → ℝ) :
    continuousDetectorAcceptProb V e intBits fracBits coins x ≤ 1 := by
  rw [continuousDetectorAcceptProb_def, div_le_one (by positivity)]
  have hcard : ((Finset.univ : Finset (Fin coins → Bool)).filter
      fun c ↦ V ((Fintype.card ι, dyadicClampedEncode e intBits fracBits x),
        List.ofFn c) = true).card ≤ 2 ^ coins := by
    calc _ ≤ (Finset.univ : Finset (Fin coins → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ coins := by simp
  exact_mod_cast hcard

/-- Borel measurability of `Statistics.continuousDetectorAcceptProb`. -/
theorem measurable_continuousDetectorAcceptProb {ι : Type*} [Fintype ι]
    (V : (ℕ × List Bool) × List Bool → Bool) (e : ι ≃ Fin (Fintype.card ι))
    (intBits fracBits coins : ℕ) :
    Measurable (continuousDetectorAcceptProb V e intBits fracBits coins) := by
  let f : List Bool → ℝ := fun vec ↦
    (((Finset.univ : Finset (Fin coins → Bool)).filter
      fun c ↦ V ((Fintype.card ι, vec), List.ofFn c) = true).card : ℝ) / (2 : ℝ) ^ coins
  have hfn : continuousDetectorAcceptProb V e intBits fracBits coins =
      fun x ↦ f (dyadicClampedEncode e intBits fracBits x) := by
    ext x; exact continuousDetectorAcceptProb_def V e intBits fracBits coins x
  rw [hfn]
  exact measurable_comp_dyadicClampedEncode e intBits fracBits f

/-- Existence of a randomized `TM2` strong detector running within `T n` steps, quantization
bits, and coin flips on inputs of index `n`. -/
def HasTimeBoundedStrongDetector (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (T : ℕ → ℕ) : Prop :=
  ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
    (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
    (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
      (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
        hT.time (continuousInputEncode
          ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
            List.ofFn c)).length ≤ T n) ∧
      Tendsto (fun n ↦ errorSum (P n) (Q n)
        (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n))) L (nhds 0)

/-- Definitional unfolding of `Statistics.HasTimeBoundedStrongDetector`. -/
lemma hasTimeBoundedStrongDetector_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (T : ℕ → ℕ) :
    HasTimeBoundedStrongDetector L e P Q T =
      (∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
        (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
          (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
            hT.time (continuousInputEncode
              ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
                List.ofFn c)).length ≤ T n) ∧
          Tendsto (fun n ↦ errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)))
            L (nhds 0)) := by
  rfl

/-- Iff characterization of `Statistics.HasTimeBoundedStrongDetector`. -/
lemma hasTimeBoundedStrongDetector_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {T : ℕ → ℕ} :
    HasTimeBoundedStrongDetector L e P Q T ↔
      ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
        (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
          (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
            hT.time (continuousInputEncode
              ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
                List.ofFn c)).length ≤ T n) ∧
          Tendsto (fun n ↦ errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)))
            L (nhds 0) := by
  exact Iff.rfl

/-- Monotonicity of `HasTimeBoundedStrongDetector` in the runtime schedule `T`. -/
theorem HasTimeBoundedStrongDetector.mono {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {T₁ T₂ : ℕ → ℕ} (h : HasTimeBoundedStrongDetector L e P Q T₁) (hT : ∀ n, T₁ n ≤ T₂ n) :
    HasTimeBoundedStrongDetector L e P Q T₂ := by
  rw [hasTimeBoundedStrongDetector_iff] at h ⊢
  rcases h with ⟨V, intBits, fracBits, coins, hTM, hbounds, htime, htend⟩
  refine ⟨V, intBits, fracBits, coins, hTM, ?_, ?_, htend⟩
  · intro n
    rcases hbounds n with ⟨h1, h2, h3⟩
    exact ⟨le_trans h1 (hT n), le_trans h2 (hT n), le_trans h3 (hT n)⟩
  · intro n x c
    exact le_trans (htime n x c) (hT n)

/-- A time-bounded strong detector yields decision-theoretic `StrongDetection`. -/
theorem HasTimeBoundedStrongDetector.strongDetection {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} {T : ℕ → ℕ}
    (h : HasTimeBoundedStrongDetector L e P Q T) :
    StrongDetection L P Q := by
  rw [hasTimeBoundedStrongDetector_iff] at h
  rcases h with ⟨V, intBits, fracBits, coins, _, _, _, htend⟩
  rw [strongDetection_iff]
  exact ⟨fun n ↦ continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n),
    fun n ↦ measurable_continuousDetectorAcceptProb _ _ _ _ _,
    fun n x ↦ ⟨continuousDetectorAcceptProb_nonneg _ _ _ _ _ _,
      continuousDetectorAcceptProb_le_one _ _ _ _ _ _⟩,
    htend⟩

/-- Existence of a randomized `TM2` `ε`-weak detector running within `T n` steps, quantization
bits, and coin flips on inputs of index `n`. -/
def HasTimeBoundedWeakDetector (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) (T : ℕ → ℕ) : Prop :=
  ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
    (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
    (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
      (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
        hT.time (continuousInputEncode
          ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
            List.ofFn c)).length ≤ T n) ∧
      ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
        (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤ 1 / 2 - ε

/-- Definitional unfolding of `Statistics.HasTimeBoundedWeakDetector`. -/
lemma hasTimeBoundedWeakDetector_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) (T : ℕ → ℕ) :
    HasTimeBoundedWeakDetector L e P Q ε T =
      (∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
        (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
          (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
            hT.time (continuousInputEncode
              ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
                List.ofFn c)).length ≤ T n) ∧
          ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤
            1 / 2 - ε) := by
  rfl

/-- Iff characterization of `Statistics.HasTimeBoundedWeakDetector`. -/
lemma hasTimeBoundedWeakDetector_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {ε : ℝ} {T : ℕ → ℕ} :
    HasTimeBoundedWeakDetector L e P Q ε T ↔
      ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (hT : Turing.TM2ComputableInTime continuousInputEncode Computability.encodeBool V),
        (∀ n, intBits n ≤ T n ∧ fracBits n ≤ T n ∧ coins n ≤ T n) ∧
          (∀ n (x : ι n → ℝ) (c : Fin (coins n) → Bool),
            hT.time (continuousInputEncode
              ((Fintype.card (ι n), dyadicClampedEncode (e n) (intBits n) (fracBits n) x),
                List.ofFn c)).length ≤ T n) ∧
          ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤
            1 / 2 - ε := by
  exact Iff.rfl

/-- Monotonicity of `HasTimeBoundedWeakDetector` in the runtime schedule `T`. -/
theorem HasTimeBoundedWeakDetector.mono {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {ε : ℝ} {T₁ T₂ : ℕ → ℕ} (h : HasTimeBoundedWeakDetector L e P Q ε T₁)
    (hT : ∀ n, T₁ n ≤ T₂ n) :
    HasTimeBoundedWeakDetector L e P Q ε T₂ := by
  rw [hasTimeBoundedWeakDetector_iff] at h ⊢
  rcases h with ⟨V, intBits, fracBits, coins, hTM, hbounds, htime, hwin⟩
  refine ⟨V, intBits, fracBits, coins, hTM, ?_, ?_, hwin⟩
  · intro n
    rcases hbounds n with ⟨h1, h2, h3⟩
    exact ⟨le_trans h1 (hT n), le_trans h2 (hT n), le_trans h3 (hT n)⟩
  · intro n x c
    exact le_trans (htime n x c) (hT n)

/-- A time-bounded `ε`-weak detector yields decision-theoretic `WeakDetection`. -/
theorem HasTimeBoundedWeakDetector.weakDetection {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} {ε : ℝ} {T : ℕ → ℕ}
    (h : HasTimeBoundedWeakDetector L e P Q ε T) :
    WeakDetection L P Q ε := by
  rw [hasTimeBoundedWeakDetector_iff] at h
  rcases h with ⟨V, intBits, fracBits, coins, _, _, _, hwin⟩
  rw [weakDetection_iff]
  exact ⟨fun n ↦ continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n),
    fun n ↦ measurable_continuousDetectorAcceptProb _ _ _ _ _,
    fun n x ↦ ⟨continuousDetectorAcceptProb_nonneg _ _ _ _ _ _,
      continuousDetectorAcceptProb_le_one _ _ _ _ _ _⟩,
    hwin⟩

/-- Existence of a randomized polynomial-time strong detector on `ι n → ℝ` (polynomial in
ambient dimension `Fintype.card (ι n)`). -/
def HasPolyTimeStrongDetector (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ)) : Prop :=
  ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
    (pInt pFrac pCoins : Polynomial ℕ),
    Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
      (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
      (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
      (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
      Tendsto (fun n ↦ errorSum (P n) (Q n)
        (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n))) L (nhds 0)

/-- Definitional unfolding of `Statistics.HasPolyTimeStrongDetector`. -/
lemma hasPolyTimeStrongDetector_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ)) :
    HasPolyTimeStrongDetector L e P Q =
      (∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (pInt pFrac pCoins : Polynomial ℕ),
        Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
          (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
          (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
          (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
          Tendsto (fun n ↦ errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)))
            L (nhds 0)) := by
  rfl

/-- Iff characterization of `Statistics.HasPolyTimeStrongDetector`. -/
lemma hasPolyTimeStrongDetector_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)} :
    HasPolyTimeStrongDetector L e P Q ↔
      ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (pInt pFrac pCoins : Polynomial ℕ),
        Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
          (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
          (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
          (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
          Tendsto (fun n ↦ errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)))
            L (nhds 0) := by
  exact Iff.rfl

private lemma length_encodeBinaryNat_le_add_one (d : ℕ) :
    (Computability.encodeBinaryNat d).length ≤ d + 1 := by
  have h1 := Computability.length_encodeBinaryNat_le d
  have h2 : Nat.log 2 d ≤ d := by
    by_cases hd : d = 0
    · simp [hd]
    · exact le_of_lt (Nat.log_lt_self 2 hd)
  omega

private noncomputable def detectorInputBoundPoly (pInt pFrac pCoins : Polynomial ℕ) :
    Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) +
    (Polynomial.C 2 * Polynomial.X * (pInt + pFrac + Polynomial.C 2) +
      Polynomial.C 2 * Polynomial.X) + pCoins

private lemma length_continuousInput_le_poly {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {intBits fracBits coins : ℕ}
    {pInt pFrac pCoins : Polynomial ℕ}
    (hInt : intBits ≤ pInt.eval (Fintype.card ι))
    (hFrac : fracBits ≤ pFrac.eval (Fintype.card ι))
    (hCoins : coins ≤ pCoins.eval (Fintype.card ι))
    (x : ι → ℝ) (c : Fin coins → Bool) :
    (continuousInputEncode
      ((Fintype.card ι, dyadicClampedEncode e intBits fracBits x), List.ofFn c)).length ≤
      (detectorInputBoundPoly pInt pFrac pCoins).eval (Fintype.card ι) := by
  rw [length_continuousInputEncode]
  have h1 := length_encodeBinaryNat_le_add_one (Fintype.card ι)
  have h2 := dyadicClampedEncode_length_le e intBits fracBits x
  have h3 : (List.ofFn c).length = coins := List.length_ofFn
  simp only [detectorInputBoundPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

/-- Every polynomial-time strong detector is `q (Fintype.card (ι n))`-time bounded for some
`q : Polynomial ℕ`. -/
theorem HasPolyTimeStrongDetector.hasTimeBoundedStrongDetector {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} (h : HasPolyTimeStrongDetector L e P Q) :
    ∃ q : Polynomial ℕ, HasTimeBoundedStrongDetector L e P Q
      (fun n ↦ q.eval (Fintype.card (ι n))) := by
  rw [hasPolyTimeStrongDetector_iff] at h
  rcases h with ⟨V, intBits, fracBits, coins, pInt, pFrac, pCoins, hPoly, hI, hF, hC, htend⟩
  rw [Computability.computableInPolyTime_iff_exists_poly] at hPoly
  rcases hPoly with ⟨pTime, hpTime⟩
  rw [Computability.computableInTime_iff] at hpTime
  rcases hpTime with ⟨hTM, hTM_le⟩
  let bPoly := detectorInputBoundPoly pInt pFrac pCoins
  let q : Polynomial ℕ := pTime.comp bPoly + pInt + pFrac + pCoins
  refine ⟨q, ?_⟩
  rw [hasTimeBoundedStrongDetector_iff]
  refine ⟨V, intBits, fracBits, coins, hTM, ?_, ?_, htend⟩
  · intro n
    have hq_eval : q.eval (Fintype.card (ι n)) =
        (pTime.comp bPoly).eval (Fintype.card (ι n)) + pInt.eval (Fintype.card (ι n)) +
          pFrac.eval (Fintype.card (ι n)) + pCoins.eval (Fintype.card (ι n)) := by
      simp only [q, Polynomial.eval_add]
    have h1 := hI n
    have h2 := hF n
    have h3 := hC n
    omega
  · intro n x c
    have hlen := length_continuousInput_le_poly (e n) (hI n) (hF n) (hC n) x c
    have hmono := Polynomial.monotone_eval_nat pTime hlen
    dsimp only at hmono
    rw [← Polynomial.eval_comp] at hmono
    have hq_ge : (pTime.comp bPoly).eval (Fintype.card (ι n)) ≤
        q.eval (Fintype.card (ι n)) := by
      simp only [q, Polynomial.eval_add]
      omega
    exact le_trans (hTM_le _) (hmono.trans hq_ge)

/-- A polynomial-time strong detector yields decision-theoretic `StrongDetection`. -/
theorem HasPolyTimeStrongDetector.strongDetection {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} (h : HasPolyTimeStrongDetector L e P Q) :
    StrongDetection L P Q := by
  rcases h.hasTimeBoundedStrongDetector with ⟨_, hT⟩
  exact hT.strongDetection

/-- Existence of a randomized polynomial-time `ε`-weak detector on `ι n → ℝ`. -/
def HasPolyTimeWeakDetector (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) : Prop :=
  ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
    (pInt pFrac pCoins : Polynomial ℕ),
    Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
      (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
      (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
      (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
      ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
        (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤ 1 / 2 - ε

/-- Definitional unfolding of `Statistics.HasPolyTimeWeakDetector`. -/
lemma hasPolyTimeWeakDetector_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) :
    HasPolyTimeWeakDetector L e P Q ε =
      (∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (pInt pFrac pCoins : Polynomial ℕ),
        Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
          (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
          (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
          (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
          ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤
            1 / 2 - ε) := by
  rfl

/-- Iff characterization of `Statistics.HasPolyTimeWeakDetector`. -/
lemma hasPolyTimeWeakDetector_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {ε : ℝ} :
    HasPolyTimeWeakDetector L e P Q ε ↔
      ∃ (V : (ℕ × List Bool) × List Bool → Bool) (intBits fracBits coins : ℕ → ℕ)
        (pInt pFrac pCoins : Polynomial ℕ),
        Computability.ComputableInPolyTime continuousInputEncode Computability.encodeBool V ∧
          (∀ n, intBits n ≤ pInt.eval (Fintype.card (ι n))) ∧
          (∀ n, fracBits n ≤ pFrac.eval (Fintype.card (ι n))) ∧
          (∀ n, coins n ≤ pCoins.eval (Fintype.card (ι n))) ∧
          ∀ᶠ n in L, 1 / 2 * errorSum (P n) (Q n)
            (continuousDetectorAcceptProb V (e n) (intBits n) (fracBits n) (coins n)) ≤
            1 / 2 - ε := by
  exact Iff.rfl

/-- Every polynomial-time `ε`-weak detector is `q (Fintype.card (ι n))`-time bounded for some
`q : Polynomial ℕ`. -/
theorem HasPolyTimeWeakDetector.hasTimeBoundedWeakDetector {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} {ε : ℝ} (h : HasPolyTimeWeakDetector L e P Q ε) :
    ∃ q : Polynomial ℕ, HasTimeBoundedWeakDetector L e P Q ε
      (fun n ↦ q.eval (Fintype.card (ι n))) := by
  rw [hasPolyTimeWeakDetector_iff] at h
  rcases h with ⟨V, intBits, fracBits, coins, pInt, pFrac, pCoins, hPoly, hI, hF, hC, hwin⟩
  rw [Computability.computableInPolyTime_iff_exists_poly] at hPoly
  rcases hPoly with ⟨pTime, hpTime⟩
  rw [Computability.computableInTime_iff] at hpTime
  rcases hpTime with ⟨hTM, hTM_le⟩
  let bPoly := detectorInputBoundPoly pInt pFrac pCoins
  let q : Polynomial ℕ := pTime.comp bPoly + pInt + pFrac + pCoins
  refine ⟨q, ?_⟩
  rw [hasTimeBoundedWeakDetector_iff]
  refine ⟨V, intBits, fracBits, coins, hTM, ?_, ?_, hwin⟩
  · intro n
    have hq_eval : q.eval (Fintype.card (ι n)) =
        (pTime.comp bPoly).eval (Fintype.card (ι n)) + pInt.eval (Fintype.card (ι n)) +
          pFrac.eval (Fintype.card (ι n)) + pCoins.eval (Fintype.card (ι n)) := by
      simp only [q, Polynomial.eval_add]
    have h1 := hI n
    have h2 := hF n
    have h3 := hC n
    omega
  · intro n x c
    have hlen := length_continuousInput_le_poly (e n) (hI n) (hF n) (hC n) x c
    have hmono := Polynomial.monotone_eval_nat pTime hlen
    dsimp only at hmono
    rw [← Polynomial.eval_comp] at hmono
    have hq_ge : (pTime.comp bPoly).eval (Fintype.card (ι n)) ≤
        q.eval (Fintype.card (ι n)) := by
      simp only [q, Polynomial.eval_add]
      omega
    exact le_trans (hTM_le _) (hmono.trans hq_ge)

/-- A polynomial-time `ε`-weak detector yields decision-theoretic `WeakDetection`. -/
theorem HasPolyTimeWeakDetector.weakDetection {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} {ε : ℝ} (h : HasPolyTimeWeakDetector L e P Q ε) :
    WeakDetection L P Q ε := by
  rcases h.hasTimeBoundedWeakDetector with ⟨_, hT⟩
  exact hT.weakDetection

/-- Super-logarithmic degree condition $D(n) = \omega(\log(\mathrm{dim}(n)))$ with
$\mathrm{dim}(n) \to \infty$. -/
def IsSuperLogDegree (L : Filter ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (D : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ Fintype.card (ι n)) L atTop ∧
    ∀ C : ℝ, ∀ᶠ n in L, C * Real.log (Fintype.card (ι n) : ℝ) ≤ (D n : ℝ)

/-- Definitional unfolding of `Statistics.IsSuperLogDegree`. -/
lemma isSuperLogDegree_def (L : Filter ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (D : ℕ → ℕ) :
    IsSuperLogDegree L ι D =
      (Tendsto (fun n ↦ Fintype.card (ι n)) L atTop ∧
        ∀ C : ℝ, ∀ᶠ n in L, C * Real.log (Fintype.card (ι n) : ℝ) ≤ (D n : ℝ)) := by
  rfl

/-- Iff characterization of `Statistics.IsSuperLogDegree`. -/
lemma isSuperLogDegree_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {D : ℕ → ℕ} :
    IsSuperLogDegree L ι D ↔
      Tendsto (fun n ↦ Fintype.card (ι n)) L atTop ∧
        ∀ C : ℝ, ∀ᶠ n in L, C * Real.log (Fintype.card (ι n) : ℝ) ≤ (D n : ℝ) := by
  exact Iff.rfl

/-- Runtime lower bound $\exp(\tilde{\Omega}(D))$ for strong detection: there exist constants
$c > 0$ and $r \in \mathbb{N}$ such that no randomized `TM2` detector succeeds within time
$\lfloor \exp(c D(n) / \log(D(n) + 2)^r) \rfloor$. -/
def RequiresExpTildeRuntimeStrong (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (D : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
    ¬ HasTimeBoundedStrongDetector L e P Q
      (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r)))

/-- Definitional unfolding of `Statistics.RequiresExpTildeRuntimeStrong`. -/
lemma requiresExpTildeRuntimeStrong_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (D : ℕ → ℕ) :
    RequiresExpTildeRuntimeStrong L e P Q D =
      (∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
        ¬ HasTimeBoundedStrongDetector L e P Q
          (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r)))) := by
  rfl

/-- Iff characterization of `Statistics.RequiresExpTildeRuntimeStrong`. -/
lemma requiresExpTildeRuntimeStrong_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {D : ℕ → ℕ} :
    RequiresExpTildeRuntimeStrong L e P Q D ↔
      ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
        ¬ HasTimeBoundedStrongDetector L e P Q
          (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r))) := by
  exact Iff.rfl

/-- Runtime lower bound $\exp(\tilde{\Omega}(D))$ for `ε`-weak detection. -/
def RequiresExpTildeRuntimeWeak (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) (D : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
    ¬ HasTimeBoundedWeakDetector L e P Q ε
      (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r)))

/-- Definitional unfolding of `Statistics.RequiresExpTildeRuntimeWeak`. -/
lemma requiresExpTildeRuntimeWeak_def (L : Filter ℕ) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))) (P Q : ∀ n, Measure (ι n → ℝ))
    (ε : ℝ) (D : ℕ → ℕ) :
    RequiresExpTildeRuntimeWeak L e P Q ε D =
      (∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
        ¬ HasTimeBoundedWeakDetector L e P Q ε
          (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r)))) := by
  rfl

/-- Iff characterization of `Statistics.RequiresExpTildeRuntimeWeak`. -/
lemma requiresExpTildeRuntimeWeak_iff {L : Filter ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))} {P Q : ∀ n, Measure (ι n → ℝ)}
    {ε : ℝ} {D : ℕ → ℕ} :
    RequiresExpTildeRuntimeWeak L e P Q ε D ↔
      ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
        ¬ HasTimeBoundedWeakDetector L e P Q ε
          (fun n ↦ Nat.floor (Real.exp (c * (D n : ℝ) / Real.log ((D n : ℝ) + 2) ^ r))) := by
  exact Iff.rfl

/-- The continuous Low-Degree Hypothesis for a testing sequence `(P, Q)` on `(ι n → ℝ)` at
degree cutoff `D`:
1. If $\chi^2_{\le D}(P_n \Vert Q_n) = O(1)$ with $D = \omega(\log N)$, then strong detection
   has no polynomial-time algorithm and requires runtime $\exp(\tilde{\Omega}(D))$.
2. If $\chi^2_{\le D}(P_n \Vert Q_n) = o(1)$ with $D = \omega(\log N)$, then weak detection has
   no polynomial-time algorithm and requires runtime $\exp(\tilde{\Omega}(D))$. -/
def ContinuousLowDegreeConjectureFor (L : Filter ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (P Q : ∀ n, Measure (ι n → ℝ))
    (hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n))
    (D : ℕ → ℕ) : Prop :=
  L.NeBot → (∀ n, IsProbabilityMeasure (P n)) → (∀ n, IsProbabilityMeasure (Q n)) →
    (IsSuperLogDegree L ι D →
        (∃ C : ℝ, ∀ᶠ n in L,
          lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n) ≤ ENNReal.ofReal C) →
        ¬ HasPolyTimeStrongDetector L e P Q ∧ RequiresExpTildeRuntimeStrong L e P Q D) ∧
      (IsSuperLogDegree L ι D →
        Tendsto (fun n ↦ lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n)) L (nhds 0) →
        ∀ ε : ℝ, 0 < ε →
          ¬ HasPolyTimeWeakDetector L e P Q ε ∧ RequiresExpTildeRuntimeWeak L e P Q ε D)

/-- Definitional unfolding of `Statistics.ContinuousLowDegreeConjectureFor`. -/
lemma continuousLowDegreeConjectureFor_def (L : Filter ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (P Q : ∀ n, Measure (ι n → ℝ))
    (hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n))
    (D : ℕ → ℕ) :
    ContinuousLowDegreeConjectureFor L e P Q hexp D =
      (L.NeBot → (∀ n, IsProbabilityMeasure (P n)) → (∀ n, IsProbabilityMeasure (Q n)) →
        (IsSuperLogDegree L ι D →
            (∃ C : ℝ, ∀ᶠ n in L,
              lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n) ≤ ENNReal.ofReal C) →
            ¬ HasPolyTimeStrongDetector L e P Q ∧ RequiresExpTildeRuntimeStrong L e P Q D) ∧
          (IsSuperLogDegree L ι D →
            Tendsto (fun n ↦ lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n)) L (nhds 0) →
            ∀ ε : ℝ, 0 < ε →
              ¬ HasPolyTimeWeakDetector L e P Q ε ∧
                RequiresExpTildeRuntimeWeak L e P Q ε D)) := by
  rfl

/-- Iff characterization of `Statistics.ContinuousLowDegreeConjectureFor`. -/
lemma continuousLowDegreeConjectureFor_iff {L : Filter ℕ} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)}
    {hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n)}
    {D : ℕ → ℕ} :
    ContinuousLowDegreeConjectureFor L e P Q hexp D ↔
      L.NeBot → (∀ n, IsProbabilityMeasure (P n)) → (∀ n, IsProbabilityMeasure (Q n)) →
        (IsSuperLogDegree L ι D →
            (∃ C : ℝ, ∀ᶠ n in L,
              lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n) ≤ ENNReal.ofReal C) →
            ¬ HasPolyTimeStrongDetector L e P Q ∧ RequiresExpTildeRuntimeStrong L e P Q D) ∧
          (IsSuperLogDegree L ι D →
            Tendsto (fun n ↦ lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n)) L (nhds 0) →
            ∀ ε : ℝ, 0 < ε →
              ¬ HasPolyTimeWeakDetector L e P Q ε ∧
                RequiresExpTildeRuntimeWeak L e P Q ε D) := by
  exact Iff.rfl

/-- Extract polynomial-time strong detection impossibility from
`ContinuousLowDegreeConjectureFor`. -/
theorem ContinuousLowDegreeConjectureFor.not_hasPolyTimeStrongDetector {L : Filter ℕ} [L.NeBot]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hQ : ∀ n, IsProbabilityMeasure (Q n)]
    {hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n)}
    {D : ℕ → ℕ} (hConj : ContinuousLowDegreeConjectureFor L e P Q hexp D)
    (hD : IsSuperLogDegree L ι D)
    (hB : ∃ C : ℝ, ∀ᶠ n in L,
      lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n) ≤ ENNReal.ofReal C) :
    ¬ HasPolyTimeStrongDetector L e P Q :=
  ((continuousLowDegreeConjectureFor_iff.mp hConj ‹_› hP hQ).1 hD hB).1

/-- Extract $\exp(\tilde{\Omega}(D))$ strong-detection runtime lower bound from
`ContinuousLowDegreeConjectureFor`. -/
theorem ContinuousLowDegreeConjectureFor.requiresExpTildeRuntimeStrong {L : Filter ℕ} [L.NeBot]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hQ : ∀ n, IsProbabilityMeasure (Q n)]
    {hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n)}
    {D : ℕ → ℕ} (hConj : ContinuousLowDegreeConjectureFor L e P Q hexp D)
    (hD : IsSuperLogDegree L ι D)
    (hB : ∃ C : ℝ, ∀ᶠ n in L,
      lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n) ≤ ENNReal.ofReal C) :
    RequiresExpTildeRuntimeStrong L e P Q D :=
  ((continuousLowDegreeConjectureFor_iff.mp hConj ‹_› hP hQ).1 hD hB).2

/-- Extract polynomial-time `ε`-weak detection impossibility from
`ContinuousLowDegreeConjectureFor`. -/
theorem ContinuousLowDegreeConjectureFor.not_hasPolyTimeWeakDetector {L : Filter ℕ} [L.NeBot]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hQ : ∀ n, IsProbabilityMeasure (Q n)]
    {hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n)}
    {D : ℕ → ℕ} (hConj : ContinuousLowDegreeConjectureFor L e P Q hexp D)
    (hD : IsSuperLogDegree L ι D)
    (htend : Tendsto (fun n ↦ lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n)) L (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ HasPolyTimeWeakDetector L e P Q ε :=
  ((continuousLowDegreeConjectureFor_iff.mp hConj ‹_› hP hQ).2 hD htend ε hε).1

/-- Extract $\exp(\tilde{\Omega}(D))$ weak-detection runtime lower bound from
`ContinuousLowDegreeConjectureFor`. -/
theorem ContinuousLowDegreeConjectureFor.requiresExpTildeRuntimeWeak {L : Filter ℕ} [L.NeBot]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {e : ∀ n, ι n ≃ Fin (Fintype.card (ι n))}
    {P Q : ∀ n, Measure (ι n → ℝ)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hQ : ∀ n, IsProbabilityMeasure (Q n)]
    {hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n)}
    {D : ℕ → ℕ} (hConj : ContinuousLowDegreeConjectureFor L e P Q hexp D)
    (hD : IsSuperLogDegree L ι D)
    (htend : Tendsto (fun n ↦ lowDegreeChiSqDiv (P n) (Q n) (hexp n) (D n)) L (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    RequiresExpTildeRuntimeWeak L e P Q ε D :=
  ((continuousLowDegreeConjectureFor_iff.mp hConj ‹_› hP hQ).2 hD htend ε hε).2

/-- No `T`-time strong detector can distinguish `Q` from itself along a nontrivial filter `L`. -/
@[simp]
theorem not_hasTimeBoundedStrongDetector_self (L : Filter ℕ) [L.NeBot] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (Q : ∀ n, Measure (ι n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)] (T : ℕ → ℕ) :
    ¬ HasTimeBoundedStrongDetector L e Q Q T := by
  intro h
  exact not_strongDetection_of_chiSqDiv_isBoundedUnder L Q Q ⟨0, Filter.Eventually.of_forall
    fun n ↦ by simp⟩ h.strongDetection

/-- No polynomial-time strong detector can distinguish `Q` from itself along `L`. -/
@[simp]
theorem not_hasPolyTimeStrongDetector_self (L : Filter ℕ) [L.NeBot] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (Q : ∀ n, Measure (ι n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)] :
    ¬ HasPolyTimeStrongDetector L e Q Q := by
  intro h
  rcases h.hasTimeBoundedStrongDetector with ⟨q, hT⟩
  exact not_hasTimeBoundedStrongDetector_self L e Q _ hT

/-- No `T`-time `ε`-weak detector can distinguish `Q` from itself for `ε > 0`. -/
theorem not_hasTimeBoundedWeakDetector_self (L : Filter ℕ) [L.NeBot] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (Q : ∀ n, Measure (ι n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    {ε : ℝ} (hε : 0 < ε) (T : ℕ → ℕ) :
    ¬ HasTimeBoundedWeakDetector L e Q Q ε T := by
  intro h
  exact not_weakDetection_self L Q hε h.weakDetection

/-- No polynomial-time `ε`-weak detector can distinguish `Q` from itself for `ε > 0`. -/
theorem not_hasPolyTimeWeakDetector_self (L : Filter ℕ) [L.NeBot] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (Q : ∀ n, Measure (ι n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    {ε : ℝ} (hε : 0 < ε) :
    ¬ HasPolyTimeWeakDetector L e Q Q ε := by
  intro h
  exact not_weakDetection_self L Q hε h.weakDetection

/-- Non-vacuity verification: `ContinuousLowDegreeConjectureFor` holds unconditionally when the
alternative and null distributions coincide (`P = Q`). -/
@[simp]
theorem continuousLowDegreeConjectureFor_self (L : Filter ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)))
    (Q : ∀ n, Measure (ι n → ℝ))
    (hexp : ∀ n, ∃ α : ℝ, 0 < α ∧ Integrable (fun x : ι n → ℝ ↦ Real.exp (α * ‖x‖)) (Q n))
    (D : ℕ → ℕ) :
    ContinuousLowDegreeConjectureFor L e Q Q hexp D := by
  rw [continuousLowDegreeConjectureFor_iff]
  intro hL hQ _
  refine ⟨fun _ _ ↦ ⟨not_hasPolyTimeStrongDetector_self L e Q, ?_⟩,
      fun _ _ ε hε ↦ ⟨not_hasPolyTimeWeakDetector_self L e Q hε, ?_⟩⟩
  · rw [requiresExpTildeRuntimeStrong_iff]
    exact ⟨1, zero_lt_one, 1, not_hasTimeBoundedStrongDetector_self L e Q _⟩
  · rw [requiresExpTildeRuntimeWeak_iff]
    exact ⟨1, zero_lt_one, 1, not_hasTimeBoundedWeakDetector_self L e Q hε _⟩

end ContinuousLowDegreeHypothesis

end Statistics
