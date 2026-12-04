module

public import PaperLib.RingTheory.Spectrum.Maximal
public import PaperLib.RingTheory.UnimodularRow.BassStableRange

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Absolute Stable Rank

For a commutative ring $R$ and an integer $d \ge 0$, Estes and Ohm's **absolute stable rank**
condition $\mathrm{ASR}_d$ (`Ring.HasASR d R`) strengthens Bass's stable range condition
$\mathrm{sr}(R) \le d - 1$ by dropping unimodularity: for every tuple
$(b_0, \dots, b_{d-1}) \in R^d$, there exist scalars $c_0, \dots, c_{d-2} \in R$ such that every
maximal ideal of $R$ containing $b_0 + c_0 b_{d-1}, \dots, b_{d-2} + c_{d-2} b_{d-1}$ already
contains $b_0, \dots, b_{d-1}$ (with $\mathrm{ASR}_0$ corresponding to `Subsingleton R`). All
results in this module hold unconditionally under standard Lean axioms.

This module develops three components inside `namespace Ring`:

1. **Absolute stable rank (`Ring.HasASR`)**:
   definition, boundary and ideal-span characterizations (`Ring.hasASR_zero_iff`,
   `Ring.hasASR_succ_iff`, `Ring.hasASR_succ_iff_span`), unimodular shortening
   (`Ring.HasASR.exists_span_eq_top_of_span_eq_top`), comparison with Bass stable range
   (`Ring.HasASR.hasStableRange`: $\mathrm{ASR}_{k+1} \implies \mathrm{sr}(R) \le k$), permanence
   under surjective ring homomorphisms and quotients (`Ring.HasASR.of_surjective`,
   `Ring.HasASR.quotient`), upward monotonicity (`Ring.HasASR.mono`), and ring-isomorphism
   invariance (`Ring.hasASR_congr`).
2. **Estes–Ohm dimension theorem**:
   if `MaximalSpectrum R` is a Noetherian topological space satisfying
   `topologicalKrullDim (MaximalSpectrum R) + 2 ≤ d`, then `Ring.HasASR d R` holds
   (`Ring.hasASR_of_noetherianSpace_maximalSpectrum`), with corollaries for Noetherian commutative
   rings (`Ring.hasASR_of_isNoetherianRing`) and quotient rings
   (`Ring.hasASR_quotient_of_noetherianSpace_maximalSpectrum`).
3. **Concrete `[Nontrivial]` witnesses and sharpness**:
   `Ring.hasASR_two_field`, `Ring.hasASR_three_int`, and the sharpness separation
   `Ring.not_hasASR_two_int` (witnessed by `(2, 5)` over $\mathbb{Z}$).

## Main declarations

- `Ring.HasASR`, `Ring.hasASR_zero_iff`, `Ring.hasASR_succ_iff`, `Ring.hasASR_succ_iff_span`,
  `Ring.HasASR.exists_span_eq_top_of_span_eq_top`, `Ring.HasASR.hasStableRange`,
  `Ring.HasASR.of_surjective`, `Ring.HasASR.quotient`, `Ring.HasASR.mono`, `Ring.hasASR_congr`.
- `Ring.hasASR_of_noetherianSpace_maximalSpectrum`, `Ring.hasASR_of_isNoetherianRing`,
  `Ring.hasASR_quotient_of_noetherianSpace_maximalSpectrum`.
- `Ring.hasASR_two_field`, `Ring.hasASR_three_int`, `Ring.not_hasASR_two_int`.

## Source correspondence

Literature:
- D. R. Estes and J. Ohm, *Stable range in commutative rings*, J. Algebra **7** (1967), 343–362.
- M. R. Stein, *Stability theorems for $K_1$, $K_2$ and related functors modeled on Chevalley
  groups*, Japan. J. Math. (N.S.) **4** (1978), 77–108.
- B. A. Magurn, W. van der Kallen, and L. N. Vaserstein, *Absolute stable rank and Witt
  cancellation for noncommutative rings*, Invent. Math. **91** (1988), 525–542.
-/

public section

namespace Ring

/-! ### 1. Absolute Stable Rank (`Ring.HasASR`) -/

section ASR

/-- A commutative ring $R$ satisfies **absolute stable rank at most $d$** ($\mathrm{ASR}_d$,
Estes–Ohm):
- for $d = 0$, $R$ is trivial (`Subsingleton R`);
- for $d = k + 1$, for every $(k + 1)$-tuple $b : \mathrm{Fin}\,(k + 1) \to R$ there exists
  $c : \mathrm{Fin}\,k \to R$ such that every maximal ideal $M$ of $R$ containing
  $b_i + c_i b_k$ for all $i < k$ already contains $b_j$ for all $j \le k$. -/
def HasASR : ℕ → (R : Type*) → [CommRing R] → Prop
  | 0, R, _ => Subsingleton R
  | k + 1, R, _ =>
      ∀ b : Fin (k + 1) → R, ∃ c : Fin k → R,
        ∀ M : Ideal R, M.IsMaximal →
          (∀ i : Fin k, b i.castSucc + c i * b (Fin.last k) ∈ M) →
          ∀ j : Fin (k + 1), b j ∈ M

/-- Boundary characterization at $d = 0$: `Ring.HasASR 0 R` holds if and only if $R$ is trivial. -/
@[simp, grind =]
theorem hasASR_zero_iff {R : Type*} [CommRing R] : HasASR 0 R ↔ Subsingleton R := Iff.rfl

/-- Unfolding characterization of `Ring.HasASR (k + 1) R`. -/
theorem hasASR_succ_iff {k : ℕ} {R : Type*} [CommRing R] :
    HasASR (k + 1) R ↔
      ∀ b : Fin (k + 1) → R, ∃ c : Fin k → R,
        ∀ M : Ideal R, M.IsMaximal →
          (∀ i : Fin k, b i.castSucc + c i * b (Fin.last k) ∈ M) →
          ∀ j : Fin (k + 1), b j ∈ M := Iff.rfl

/-- Ideal-span reformulation of `Ring.HasASR (k + 1) R`: every maximal ideal containing
$\langle b_0 + c_0 b_k, \dots, b_{k-1} + c_{k-1} b_k \rangle$ already contains
$\langle b_0, \dots, b_k \rangle$. -/
theorem hasASR_succ_iff_span {k : ℕ} {R : Type*} [CommRing R] :
    HasASR (k + 1) R ↔
      ∀ b : Fin (k + 1) → R, ∃ c : Fin k → R,
        ∀ M : Ideal R, M.IsMaximal →
          Ideal.span (Set.range fun i : Fin k ↦ b i.castSucc + c i * b (Fin.last k)) ≤ M →
          Ideal.span (Set.range b) ≤ M := by
  simp only [hasASR_succ_iff, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- For a commutative ring $R$ satisfying `Ring.HasASR (k + 1) R`, any unimodular $(k + 1)$-tuple
$b : \mathrm{Fin}\,(k + 1) \to R$ (generating $\top$) can be shortened to a unimodular $k$-tuple
$i \mapsto b_i + c_i b_k$ generating $\top$. -/
theorem HasASR.exists_span_eq_top_of_span_eq_top {k : ℕ} {R : Type*} [CommRing R]
    (h : HasASR (k + 1) R) {b : Fin (k + 1) → R} (hb : Ideal.span (Set.range b) = ⊤) :
    ∃ c : Fin k → R,
      Ideal.span (Set.range fun i : Fin k ↦ b i.castSucc + c i * b (Fin.last k)) = ⊤ := by
  obtain ⟨c, hc⟩ := hasASR_succ_iff_span.mp h b
  refine ⟨c, ?_⟩
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have htop : (⊤ : Ideal R) ≤ M := hb ▸ hc M hM hle
  exact hM.ne_top (top_unique htop)

/-- Over a commutative ring $R$, absolute stable rank $\mathrm{ASR}_{k+1}$ implies Bass stable
range $\mathrm{sr}(R) \le k$. -/
theorem HasASR.hasStableRange {k : ℕ} {R : Type*} [CommRing R] (h : HasASR (k + 1) R) :
    HasStableRange k R := by
  refine hasStableRange_iff.mpr fun a x bLast z hab ↦ ?_
  let b : Fin (k + 1) → R := Fin.snoc a bLast
  have hb_top : Ideal.span (Set.range b) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hab]
    refine Ideal.add_mem _ ?_ ?_
    · rw [dotProduct]
      refine Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (x i) ?_
      exact Ideal.subset_span ⟨i.castSucc, by simp [b]⟩
    · exact Ideal.mul_mem_left _ z (Ideal.subset_span ⟨Fin.last k, by simp [b]⟩)
  obtain ⟨c, hc⟩ := h.exists_span_eq_top_of_span_eq_top hb_top
  have hmem : (1 : R) ∈ Ideal.span (Set.range fun i : Fin k ↦ a i + c i * bLast) := by
    have heq : (fun i : Fin k ↦ b i.castSucc + c i * b (Fin.last k)) =
        (fun i : Fin k ↦ a i + c i * bLast) := by
      ext i
      simp [b]
    rw [← heq, hc]
    trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact ⟨c, u, by simpa [dotProduct, smul_eq_mul] using hu⟩

/-- Surjective ring homomorphisms preserve `Ring.HasASR d`. -/
theorem HasASR.of_surjective {d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (h : HasASR d R) : HasASR d S := by
  cases d with
  | zero =>
    have : Subsingleton R := h
    exact Function.Surjective.subsingleton hf
  | succ k =>
    intro b'
    choose b hb using fun j ↦ hf (b' j)
    obtain ⟨c, hc⟩ := h b
    refine ⟨f ∘ c, fun M hM hmem j ↦ ?_⟩
    have hMc : (M.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
    have hmem' : ∀ i : Fin k, b i.castSucc + c i * b (Fin.last k) ∈ M.comap f := fun i ↦ by
      change f (b i.castSucc + c i * b (Fin.last k)) ∈ M
      simpa only [Function.comp_apply, map_add, map_mul, hb] using hmem i
    have hj : b j ∈ M.comap f := hc (M.comap f) hMc hmem' j
    simpa only [Ideal.mem_comap, hb j] using hj

/-- Quotient rings inherit `Ring.HasASR d`. -/
theorem HasASR.quotient {d : ℕ} {R : Type*} [CommRing R] (I : Ideal R) (h : HasASR d R) :
    HasASR d (R ⧸ I) :=
  h.of_surjective Ideal.Quotient.mk_surjective

private lemma hasASR_succ_of_hasASR {d : ℕ} {R : Type*} [CommRing R] (h : HasASR d R) :
    HasASR (d + 1) R := by
  cases d with
  | zero =>
    have : Subsingleton R := h
    intro b
    exact ⟨Fin.elim0, fun M hM _ ↦ absurd (Subsingleton.elim M ⊤) hM.ne_top⟩
  | succ k =>
    intro b
    let b' : Fin (k + 1) → R := fun j ↦ b j.succ
    obtain ⟨c', hc'⟩ := h b'
    let c : Fin (k + 1) → R := Fin.cons 0 c'
    refine ⟨c, fun M hM hmem ↦ ?_⟩
    have h0 : b 0 ∈ M := by
      have hm0 := hmem 0
      simpa [c] using hm0
    have htail : ∀ i : Fin k, b' i.castSucc + c' i * b' (Fin.last k) ∈ M := fun i ↦ by
      have hmi := hmem i.succ
      simpa only [b', c, Fin.cons_succ, Fin.castSucc_succ, Fin.succ_last] using hmi
    have hall : ∀ j : Fin (k + 1), b' j ∈ M := hc' M hM htail
    refine Fin.cases h0 hall

/-- Upward monotonicity of absolute stable rank: if $d_1 \le d_2$ and `Ring.HasASR d₁ R`, then
`Ring.HasASR d₂ R`. -/
theorem HasASR.mono {d₁ d₂ : ℕ} {R : Type*} [CommRing R] (hle : d₁ ≤ d₂) (h : HasASR d₁ R) :
    HasASR d₂ R := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasASR_succ_of_hasASR ih

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail `Ring.HasASR d`. -/
theorem hasASR_congr {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    HasASR d R ↔ HasASR d S :=
  ⟨fun h ↦ h.of_surjective (f := e.toRingHom) e.surjective,
    fun h ↦ h.of_surjective (f := e.symm.toRingHom) e.symm.surjective⟩

end ASR

/-! ### 2. Estes–Ohm Dimension Theorem -/

section DimensionTheorem

private lemma mem_all_of_shifted_and_last {k : ℕ} {R : Type*} [CommRing R] {b : Fin (k + 1) → R}
    {c : Fin k → R} {M : Ideal R} (hmem : ∀ i : Fin k, b i.castSucc + c i * b (Fin.last k) ∈ M)
    (hlast : b (Fin.last k) ∈ M) : ∀ j : Fin (k + 1), b j ∈ M := by
  refine Fin.lastCases hlast fun i ↦ ?_
  have h1 := hmem i
  have h2 : c i * b (Fin.last k) ∈ M := M.mul_mem_left (c i) hlast
  simpa using M.sub_mem h1 h2

/-- The vanishing ideal of an irreducible subset of `MaximalSpectrum R` is a prime ideal. -/
private lemma isPrime_vanishingIdeal_of_isIrreducible {R : Type*} [CommRing R]
    {Z : Set (MaximalSpectrum R)} (hZ : IsIrreducible Z) :
    (MaximalSpectrum.vanishingIdeal Z).IsPrime := by
  refine ⟨?_, fun {x y} hxy ↦ ?_⟩
  · intro htop
    obtain ⟨m, hm⟩ := hZ.nonempty
    have h1 : (1 : R) ∈ MaximalSpectrum.vanishingIdeal Z := htop ▸ Submodule.mem_top
    exact m.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem m.asIdeal
      (MaximalSpectrum.mem_vanishingIdeal.mp h1 m hm) isUnit_one)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hx, hy⟩ := hnot
    rw [MaximalSpectrum.mem_vanishingIdeal] at hx hy
    push Not at hx hy
    obtain ⟨mx, hmxZ, hmx⟩ := hx
    obtain ⟨my, hmyZ, hmy⟩ := hy
    have hne := hZ.isPreirreducible (MaximalSpectrum.basicOpen x : Set (MaximalSpectrum R))
      (MaximalSpectrum.basicOpen y : Set (MaximalSpectrum R))
      (MaximalSpectrum.basicOpen x).isOpen (MaximalSpectrum.basicOpen y).isOpen
      ⟨mx, hmxZ, hmx⟩ ⟨my, hmyZ, hmy⟩
    obtain ⟨m, hmZ, hmx', hmy'⟩ := hne
    have hxyM : x * y ∈ m.asIdeal := MaximalSpectrum.mem_vanishingIdeal.mp hxy m hmZ
    exact (m.isMaximal.isPrime.mem_or_mem hxyM).elim hmx' hmy'

/-- The image under `Subtype.val` of an irreducible component of a closed subset `F` is closed and
irreducible in the ambient space. -/
private lemma subtype_val_image_mem_irreducibleComponents {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) {U : Set F} (hU : U ∈ irreducibleComponents F) :
    IsClosed ((Subtype.val : F → X) '' U) ∧ IsIrreducible ((Subtype.val : F → X) '' U) ∧
      ((Subtype.val : F → X) '' U) ⊆ F := by
  have hUc : IsClosed U := isClosed_of_mem_irreducibleComponents U hU
  have hcl : IsClosed ((Subtype.val : F → X) '' U) :=
    hF.isClosedEmbedding_subtypeVal.isClosedMap U hUc
  have hirr : IsIrreducible ((Subtype.val : F → X) '' U) :=
    hU.1.image _ continuous_subtype_val.continuousOn
  exact ⟨hcl, hirr, Subtype.coe_image_subset F U⟩

/-- Distinct irreducible components of a closed subset `F ⊆ MaximalSpectrum R` have incomparable
vanishing ideals. -/
private lemma not_le_vanishingIdeal_of_ne_irreducibleComponents {R : Type*} [CommRing R]
    {F : Set (MaximalSpectrum R)} (hF : IsClosed F) {U V : Set F}
    (hU : U ∈ irreducibleComponents F) (hV : V ∈ irreducibleComponents F) (hUV : U ≠ V) :
    ¬ MaximalSpectrum.vanishingIdeal ((Subtype.val : F → MaximalSpectrum R) '' U) ≤
      MaximalSpectrum.vanishingIdeal ((Subtype.val : F → MaximalSpectrum R) '' V) := by
  intro hle
  obtain ⟨hUc, _, _⟩ := subtype_val_image_mem_irreducibleComponents hF hU
  have hsub_img : ((Subtype.val : F → MaximalSpectrum R) '' V) ⊆
      ((Subtype.val : F → MaximalSpectrum R) '' U) := by
    have h1 := (MaximalSpectrum.gc_ideal R).monotone_l hle
    change MaximalSpectrum.zeroLocus (MaximalSpectrum.vanishingIdeal (Subtype.val '' V) : Set R) ⊆
      MaximalSpectrum.zeroLocus (MaximalSpectrum.vanishingIdeal (Subtype.val '' U) : Set R) at h1
    rw [MaximalSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      MaximalSpectrum.zeroLocus_vanishingIdeal_eq_closure, hUc.closure_eq] at h1
    exact subset_closure.trans h1
  have hVU : V ⊆ U := fun x hx ↦ by
    obtain ⟨y, hyU, hyx⟩ := hsub_img ⟨x, hx, rfl⟩
    exact Subtype.ext hyx ▸ hyU
  exact hUV (le_antisymm (hV.2 hU.1 hVU) hVU)

/-- For any ideal `I` in a ring with Noetherian maximal spectrum, and any `b₀, bLast : R`, there
exists `c : R` such that no irreducible component `U` of `V_max(I)` avoiding `bLast` contains
`b₀ + c * bLast` in its vanishing ideal. -/
private lemma exists_avoid_components {R : Type*} [CommRing R]
    [TopologicalSpace.NoetherianSpace (MaximalSpectrum R)] (I : Ideal R) (b₀ bLast : R) :
    ∃ c : R, ∀ U ∈ irreducibleComponents (MaximalSpectrum.zeroLocus (I : Set R)),
      bLast ∉ MaximalSpectrum.vanishingIdeal (Subtype.val '' U) →
      b₀ + c * bLast ∉ MaximalSpectrum.vanishingIdeal (Subtype.val '' U) := by
  classical
  let F : Set (MaximalSpectrum R) := MaximalSpectrum.zeroLocus (I : Set R)
  have hF : IsClosed F := MaximalSpectrum.isClosed_zeroLocus (I : Set R)
  have hfin : (irreducibleComponents F).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let P : Set F → Ideal R := fun U ↦ MaximalSpectrum.vanishingIdeal (Subtype.val '' U)
  let X : Finset (Set F) := hfin.toFinset.filter (fun U ↦ bLast ∉ P U)
  let Y : Finset (Set F) := X.filter (fun U ↦ b₀ ∈ P U)
  have hne_exists : ∀ A B : Set F, A ∈ X → B ∈ X → A ≠ B → ∃ z : R, z ∈ P A ∧ z ∉ P B := by
    intro A B hAX hBX hAB
    have hA : A ∈ irreducibleComponents F := hfin.mem_toFinset.mp (Finset.mem_filter.mp hAX).1
    have hB : B ∈ irreducibleComponents F := hfin.mem_toFinset.mp (Finset.mem_filter.mp hBX).1
    have hnle := not_le_vanishingIdeal_of_ne_irreducibleComponents hF hA hB hAB
    exact IsConcreteLE.not_le_iff_exists.mp hnle
  let z : Set F → Set F → R := fun A B ↦
    if h : A ∈ X ∧ B ∈ X ∧ A ≠ B then (hne_exists A B h.1 h.2.1 h.2.2).choose else 0
  have hz_mem : ∀ {A B : Set F}, A ∈ X → B ∈ X → A ≠ B → z A B ∈ P A := fun {A B} hA hB hne ↦ by
    dsimp only [z]
    rw [dite_eq_left ⟨hA, hB, hne⟩]
    exact (hne_exists A B hA hB hne).choose_spec.1
  have hz_notMem : ∀ {A B : Set F}, A ∈ X → B ∈ X → A ≠ B → z A B ∉ P B :=
    fun {A B} hA hB hne ↦ by
      dsimp only [z]
      rw [dite_eq_left ⟨hA, hB, hne⟩]
      exact (hne_exists A B hA hB hne).choose_spec.2
  let c : R := ∑ B ∈ Y, ∏ A ∈ X.erase B, z A B
  refine ⟨c, fun U hU hbLast ↦ ?_⟩
  have hUX : U ∈ X := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hU, hbLast⟩
  have hPU_prime : (P U).IsPrime :=
    isPrime_vanishingIdeal_of_isIrreducible
      (subtype_val_image_mem_irreducibleComponents hF hU).2.1
  have hterm_mem : ∀ B ∈ Y, B ≠ U → (∏ A ∈ X.erase B, z A B) ∈ P U := fun B hBY hBU ↦ by
    have hBX : B ∈ X := (Finset.mem_filter.mp hBY).1
    have hU_in : U ∈ X.erase B := Finset.mem_erase.mpr ⟨hBU.symm, hUX⟩
    rw [← Finset.mul_prod_erase (X.erase B) (fun A ↦ z A B) hU_in]
    exact (P U).mul_mem_right _ (hz_mem hUX hBX hBU.symm)
  by_cases hb0 : b₀ ∈ P U
  · have hUY : U ∈ Y := Finset.mem_filter.mpr ⟨hUX, hb0⟩
    have hc_notMem : c ∉ P U := by
      rw [show c = (∏ A ∈ X.erase U, z A U) + ∑ B ∈ Y.erase U, ∏ A ∈ X.erase B, z A B from
        (Finset.add_sum_erase Y _ hUY).symm]
      have hrest : (∑ B ∈ Y.erase U, ∏ A ∈ X.erase B, z A B) ∈ P U :=
        Submodule.sum_mem _ fun B hB ↦ hterm_mem B (Finset.mem_of_mem_erase hB)
          (Finset.ne_of_mem_erase hB)
      have hdiag : (∏ A ∈ X.erase U, z A U) ∉ P U := by
        intro hmem
        obtain ⟨A, hA, hAz⟩ := hPU_prime.prod_mem_iff.mp hmem
        exact hz_notMem (Finset.mem_of_mem_erase hA) hUX (Finset.ne_of_mem_erase hA) hAz
      intro hsum
      exact hdiag (by simpa using (P U).sub_mem hsum hrest)
    intro hmem
    have hmul : c * bLast ∈ P U := by simpa using (P U).sub_mem hmem hb0
    exact (hPU_prime.mem_or_mem hmul).elim hc_notMem hbLast
  · have hc_mem : c ∈ P U := Submodule.sum_mem _ fun B hBY ↦ by
      have hBU : B ≠ U := fun h ↦ hb0 (h ▸ (Finset.mem_filter.mp hBY).2)
      exact hterm_mem B hBY hBU
    intro hmem
    exact hb0 (by simpa using (P U).sub_mem hmem ((P U).mul_mem_right bLast hc_mem))

/-- Lifting an irreducible closed subset `Z ⊆ V_max(I)` to an irreducible component of `V_max(I)`.
-/
private lemma exists_irreducibleComponent_containing {R : Type*} [CommRing R] (I : Ideal R)
    (Z : TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R))
    (hZI : (Z : Set (MaximalSpectrum R)) ⊆ MaximalSpectrum.zeroLocus (I : Set R)) :
    ∃ U ∈ irreducibleComponents (MaximalSpectrum.zeroLocus (I : Set R)),
      (Z : Set (MaximalSpectrum R)) ⊆ Subtype.val '' U := by
  let F : Set (MaximalSpectrum R) := MaximalSpectrum.zeroLocus (I : Set R)
  let Z' : Set F := Subtype.val ⁻¹' (Z : Set (MaximalSpectrum R))
  have hZ'_img : (Subtype.val : F → MaximalSpectrum R) '' Z' = (Z : Set (MaximalSpectrum R)) := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact hZI
  have hZ'_irr : IsIrreducible Z' := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hxZ⟩ := Z.isIrreducible.nonempty
      exact ⟨⟨x, hZI hxZ⟩, hxZ⟩
    · intro U V hUo hVo hUZ hVZ
      obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hVo
      obtain ⟨⟨u, huF⟩, huZ, huU⟩ := hUZ
      obtain ⟨⟨v, hvF⟩, hvZ, hvV⟩ := hVZ
      obtain ⟨x, hxZ, hxU, hxV⟩ :=
        Z.isIrreducible.isPreirreducible U' V' hU'o hV'o ⟨u, huZ, huU⟩ ⟨v, hvZ, hvV⟩
      exact ⟨⟨x, hZI hxZ⟩, hxZ, hxU, hxV⟩
  obtain ⟨U, hU, hZ'U⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible Z' hZ'_irr
  refine ⟨U, hU, ?_⟩
  rw [← hZ'_img]
  exact Set.image_mono hZ'U

/-- Core inductive invariant for the Estes–Ohm dimension theorem:
after `m` steps have produced ideal `I` with `k` entries remaining, if every irreducible closed
subset `Z ⊆ V_max(I)` avoiding `bLast` starts an `LTSeries` of length `m` in
`IrreducibleCloseds (MaximalSpectrum R)`, and no `LTSeries` has length `m + k`, then there exist
scalars `c : Fin k → R` forcing `bLast ∈ M` for every maximal ideal `M ≥ I` containing all
`b i + c i * bLast`. -/
private lemma exists_tuple_of_ltSeries_invariant {R : Type*} [CommRing R]
    [TopologicalSpace.NoetherianSpace (MaximalSpectrum R)] :
    ∀ {k : ℕ} (m : ℕ) (b : Fin k → R) (bLast : R) (I : Ideal R),
      (∀ (Z : TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)),
        (Z : Set (MaximalSpectrum R)) ⊆ MaximalSpectrum.zeroLocus (I : Set R) →
        bLast ∉ MaximalSpectrum.vanishingIdeal (Z : Set (MaximalSpectrum R)) →
        ∃ p : LTSeries (TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)),
          p.length = m ∧ p.head = Z) →
      (∀ p : LTSeries (TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)),
        p.length ≠ m + k) →
      ∃ c : Fin k → R, ∀ M : Ideal R, M.IsMaximal → I ≤ M →
        (∀ i : Fin k, b i + c i * bLast ∈ M) → bLast ∈ M := by
  intro k
  induction k with
  | zero =>
    intro m _ bLast I hinv hno
    refine ⟨Fin.elim0, fun M hM hIM _ ↦ ?_⟩
    by_contra hbLast
    let pt : MaximalSpectrum R := ⟨M, hM⟩
    let Z : TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R) :=
      ⟨{pt}, isIrreducible_singleton, isClosed_singleton⟩
    have hZI : (Z : Set (MaximalSpectrum R)) ⊆ MaximalSpectrum.zeroLocus (I : Set R) := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hIM
    have hZbLast : bLast ∉ MaximalSpectrum.vanishingIdeal (Z : Set (MaximalSpectrum R)) := by
      intro hmem
      exact hbLast (MaximalSpectrum.mem_vanishingIdeal.mp hmem pt rfl)
    obtain ⟨p, hplen, _⟩ := hinv Z hZI hZbLast
    exact hno p (by simpa using hplen)
  | succ k ih =>
    intro m b bLast I hinv hno
    obtain ⟨c₀, hc₀⟩ := exists_avoid_components I (b 0) bLast
    obtain ⟨c', hc'⟩ :=
      ih (m + 1) (Fin.tail b) bLast (I ⊔ Ideal.span {b 0 + c₀ * bLast})
        (fun Z hZsup hZbLast ↦ by
          have hZI : (Z : Set (MaximalSpectrum R)) ⊆ MaximalSpectrum.zeroLocus (I : Set R) :=
            hZsup.trans (by rw [MaximalSpectrum.zeroLocus_sup]; exact Set.inter_subset_left)
          have hZb0 : b 0 + c₀ * bLast ∈
              MaximalSpectrum.vanishingIdeal (Z : Set (MaximalSpectrum R)) := by
            have hZsp : (Z : Set (MaximalSpectrum R)) ⊆
                MaximalSpectrum.zeroLocus (Ideal.span {b 0 + c₀ * bLast} : Set R) :=
              hZsup.trans (by rw [MaximalSpectrum.zeroLocus_sup]; exact Set.inter_subset_right)
            exact MaximalSpectrum.subset_zeroLocus_iff_le_vanishingIdeal.mp hZsp
              (Ideal.subset_span rfl)
          obtain ⟨U, hU, hZU⟩ := exists_irreducibleComponent_containing I Z hZI
          have hF : IsClosed (MaximalSpectrum.zeroLocus (I : Set R)) :=
            MaximalSpectrum.isClosed_zeroLocus (I : Set R)
          obtain ⟨hWcl, hWirr, hWI⟩ := subtype_val_image_mem_irreducibleComponents hF hU
          let W : TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R) :=
            ⟨Subtype.val '' U, hWirr, hWcl⟩
          have hWle : Z ≤ W := hZU
          have hWbLast : bLast ∉ MaximalSpectrum.vanishingIdeal (W : Set (MaximalSpectrum R)) :=
            fun hmem ↦ hZbLast ((MaximalSpectrum.gc_ideal R).monotone_u hZU hmem)
          have hWb0 : b 0 + c₀ * bLast ∉
              MaximalSpectrum.vanishingIdeal (W : Set (MaximalSpectrum R)) :=
            hc₀ U hU hWbLast
          have hZltW : Z < W := lt_of_le_of_ne hWle (fun hEq ↦ hWb0 (hEq ▸ hZb0))
          obtain ⟨q, hqlen, hqhead⟩ := hinv W hWI hWbLast
          exact ⟨q.cons Z (hqhead ▸ hZltW), by simp [hqlen], rfl⟩)
        (fun p hp ↦ hno p (by omega))
    refine ⟨Fin.cons c₀ c', fun M hM hIM hmem ↦ ?_⟩
    have h0 : b 0 + c₀ * bLast ∈ M := by simpa using hmem 0
    have hsup : I ⊔ Ideal.span {b 0 + c₀ * bLast} ≤ M :=
      sup_le hIM (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h0))
    exact hc' M hM hsup fun i ↦ by simpa [Fin.tail] using hmem i.succ

/-- **Estes–Ohm dimension theorem**: if `MaximalSpectrum R` is a Noetherian topological space and
`topologicalKrullDim (MaximalSpectrum R) + 2 ≤ d`, then $R$ satisfies `Ring.HasASR d R`. -/
theorem hasASR_of_noetherianSpace_maximalSpectrum {R : Type*} [CommRing R]
    [TopologicalSpace.NoetherianSpace (MaximalSpectrum R)] {d : ℕ}
    (h : topologicalKrullDim (MaximalSpectrum R) + 2 ≤ (d : WithBot ℕ∞)) :
    HasASR d R := by
  cases d with
  | zero =>
    rw [hasASR_zero_iff]
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    obtain ⟨M, hM⟩ := Ideal.exists_maximal R
    have hne : Nonempty (TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)) :=
      ⟨⟨{⟨M, hM⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (MaximalSpectrum R) :=
      Order.krullDim_nonneg
    have h2 : (2 : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
      calc (2 : WithBot ℕ∞) = 0 + 2 := by simp
        _ ≤ topologicalKrullDim (MaximalSpectrum R) + 2 := add_le_add_left h0 2
        _ ≤ (0 : WithBot ℕ∞) := by simpa using h
    exact absurd h2 (by decide)
  | succ k =>
    intro b
    obtain ⟨c, hc⟩ := exists_tuple_of_ltSeries_invariant 0 (Fin.init b) (b (Fin.last k)) ⊥
      (fun Z _ _ ↦ ⟨RelSeries.singleton _ Z, rfl, rfl⟩) (fun p hplen ↦ by
        have hle : (p.length : WithBot ℕ∞) ≤ topologicalKrullDim (MaximalSpectrum R) :=
          Order.LTSeries.length_le_krullDim p
        rw [zero_add] at hplen
        rw [hplen] at hle
        have hsum : ((k : WithBot ℕ∞) + 2) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) :=
          (add_le_add_left hle 2).trans h
        have hnat : k + 2 ≤ k + 1 := by exact_mod_cast hsum
        omega)
    refine ⟨c, fun M hM hmem ↦ mem_all_of_shifted_and_last hmem ?_⟩
    refine hc M hM bot_le fun i ↦ ?_
    simpa [Fin.init] using hmem i

/-- Every Noetherian commutative ring $R$ with `ringKrullDim R + 2 ≤ d` satisfies
`Ring.HasASR d R`. -/
theorem hasASR_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] {d : ℕ}
    (h : ringKrullDim R + 2 ≤ (d : WithBot ℕ∞)) :
    HasASR d R := by
  have : TopologicalSpace.NoetherianSpace (MaximalSpectrum R) :=
    MaximalSpectrum.isEmbedding_toPrimeSpectrum.isInducing.noetherianSpace
  have hdim : topologicalKrullDim (MaximalSpectrum R) ≤ ringKrullDim R := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact MaximalSpectrum.isEmbedding_toPrimeSpectrum.isInducing.topologicalKrullDim_le
  exact hasASR_of_noetherianSpace_maximalSpectrum ((add_le_add_left hdim 2).trans h)

/-- Quotient permanence under the Estes–Ohm dimension hypothesis: if `MaximalSpectrum R` is
Noetherian with `topologicalKrullDim (MaximalSpectrum R) + 2 ≤ d`, then every quotient `R ⧸ I`
satisfies `Ring.HasASR d (R ⧸ I)`. -/
theorem hasASR_quotient_of_noetherianSpace_maximalSpectrum {R : Type*} [CommRing R]
    [TopologicalSpace.NoetherianSpace (MaximalSpectrum R)] {d : ℕ}
    (h : topologicalKrullDim (MaximalSpectrum R) + 2 ≤ (d : WithBot ℕ∞)) (I : Ideal R) :
    HasASR d (R ⧸ I) :=
  (hasASR_of_noetherianSpace_maximalSpectrum h).quotient I

end DimensionTheorem

/-! ### 3. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- Every field $K$ has absolute stable rank at most $2$ (`Ring.HasASR 2 K`). -/
theorem hasASR_two_field {K : Type*} [Field K] : HasASR 2 K :=
  hasASR_of_isNoetherianRing (by simp [ringKrullDim_eq_zero_of_field])

/-- The ring of integers $\mathbb{Z}$ has absolute stable rank at most $3$ (`Ring.HasASR 3 ℤ`). -/
theorem hasASR_three_int : HasASR 3 ℤ := by
  have h1 : ringKrullDim ℤ ≤ 1 := by
    rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  refine hasASR_of_isNoetherianRing ?_
  calc ringKrullDim ℤ + 2 ≤ 1 + 2 := add_le_add_left h1 2
    _ = ((3 : ℕ) : WithBot ℕ∞) := by norm_num

/-- Concrete sharpness counterexample: $\mathbb{Z}$ does not satisfy `Ring.HasASR 2 ℤ`, witnessed
by the unimodular pair $(2, 5)$ since $2 + 5 c \ne \pm 1$ for every $c \in \mathbb{Z}$. -/
theorem not_hasASR_two_int : ¬ HasASR 2 ℤ := by
  intro h
  obtain ⟨c, hc⟩ := h ![2, 5]
  let a : ℤ := 2 + c 0 * 5
  have hnu : ¬ IsUnit a := by
    rw [Int.isUnit_iff]
    omega
  have hspan_ne : Ideal.span {a} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hnu
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a}) hspan_ne
  have hmem : ∀ i : Fin 1,
      (![2, 5] : Fin 2 → ℤ) i.castSucc + c i * (![2, 5] : Fin 2 → ℤ) 1 ∈ M := by
    intro i
    fin_cases i
    exact hle (Ideal.mem_span_singleton_self a)
  have h2 : (2 : ℤ) ∈ M := hc M hM hmem 0
  have h5 : (5 : ℤ) ∈ M := hc M hM hmem 1
  have h1 : (1 : ℤ) ∈ M := by
    have hcomb : 5 - 2 * 2 ∈ M := M.sub_mem h5 (M.mul_mem_left 2 h2)
    simpa using hcomb
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)

end Witnesses

end Ring
