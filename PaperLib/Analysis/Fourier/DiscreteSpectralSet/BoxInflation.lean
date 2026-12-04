module

public import PaperLib.Analysis.Fourier.DiscreteSpectralSet.Basic
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Torus-Lattice Pairing and Scale-$M$ $q$-Adic Box Inflation on $\mathbb{Z}^d$

Connects discrete spectral sets on finite discrete tori `Fin d → ZMod q` with discrete spectral
sets on integer lattices `Fin d → ℤ` paired against `Fin d → AddCircle (1 : ℝ)`:

1. **Pontryagin pairing between `(ℝ/ℤ)^d` and `ℤ^d` (`PaperLib.AddCircle.piIntCircleAddChar`)**:
   each $\xi \in (\mathbb{R}/\mathbb{Z})^d$ induces a unitary character
   $x \mapsto \prod_{j=1}^d e^{2\pi i \xi_j x_j}$ on $\mathbb{Z}^d$, with injectivity and
   `[Nontrivial]` witnesses.
2. **Scale-$M$ $q$-adic box inflation (`PaperLib.AddChar.boxInflateSet`,
   `PaperLib.AddChar.boxInflateTorusFreq`)**: lifts any discrete spectral pair on
   `Fin d → ZMod q` to a discrete spectral pair of cardinality $|\Omega_0|\,M^d$ on `Fin d → ℤ`
   (`PaperLib.AddChar.isDiscreteSpectralPair_boxInflateSet`).

## Main definitions

* `PaperLib.AddCircle.piIntCircleAddChar`: unitary character on `Fin d → ℤ` induced by a torus
  frequency in `Fin d → AddCircle (1 : ℝ)`.
* `PaperLib.AddChar.intCubeIco`: discrete integer cube $[0, M)_{\mathbb{Z}}^d$.
* `PaperLib.AddChar.boxInflateSet`: scale-$M$ $q$-adic spatial box inflation in `Fin d → ℤ`.
* `PaperLib.AddChar.boxInflateTorusFreq`: scale-$M$ $q$-adic torus frequency inflation in
  `Fin d → AddCircle (1 : ℝ)`.

## Main results

* `PaperLib.AddCircle.piIntCircleAddChar_coe_eq_prod_fourier`,
  `PaperLib.AddCircle.piIntCircleAddChar_injective`,
  `PaperLib.AddCircle.instNontrivialAddCharPiIntCircle`.
* `PaperLib.AddChar.finite_intCubeIco`, `PaperLib.AddChar.ncard_intCubeIco`,
  `PaperLib.AddChar.boxInflateSet_subset_intCubeIco`, `PaperLib.AddChar.finite_boxInflateSet`,
  `PaperLib.AddChar.nonempty_boxInflateSet`, `PaperLib.AddChar.ncard_boxInflateSet`,
  `PaperLib.AddChar.finite_boxInflateTorusFreq`, `PaperLib.AddChar.ncard_boxInflateTorusFreq`,
  `PaperLib.AddChar.isDiscreteSpectralPair_boxInflateSet`.

## References

* T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical Research Letters
  11 (2004), no. 2, 251–258, DOI: `10.4310/mrl.2004.v11.n2.a8`.
* M. Matolcsi, *Fuglede's conjecture fails in dimension 4*, Proceedings of the American
  Mathematical Society 133 (2005), no. 10, 3021–3026, DOI: `10.1090/s0002-9939-05-07874-3`.
* M. N. Kolountzakis and M. Matolcsi, *Tiles with no spectra*, Forum Mathematicum 18 (2006),
  no. 3, DOI: `10.1515/forum.2006.026`.
* B. Farkas, M. Matolcsi, and P. Móra, *On Fuglede's conjecture and the existence of universal
  spectra*, Journal of Fourier Analysis and Applications 12 (2006), no. 5, 483–494,
  DOI: `10.1007/s00041-005-5069-7`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons (1990),
  DOI: `10.1002/9781118165621`, ISBN `978-0-471-52364-2`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press (2015),
  DOI: `10.1201/b19172`.
-/

public section
noncomputable section

open Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise

/-! ### 1. Torus pairing on $\mathbb{Z}^d$ and scale-$M$ $q$-adic box inflation -/

namespace PaperLib.AddCircle

section TorusIntPairing

variable {d : ℕ}

/-- The unitary additive character $x \mapsto \prod_{j=1}^d \mathrm{toCircle}(x_j \cdot \xi_j)$ on
`Fin d → ℤ` induced by a torus frequency $\xi \in (\mathbb{R}/\mathbb{Z})^d$. -/
def piIntCircleAddChar (ξ : Fin d → _root_.AddCircle (1 : ℝ)) :
    _root_.AddChar (Fin d → ℤ) Circle where
  toFun x := ∏ j : Fin d, _root_.AddCircle.toCircle (x j • ξ j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Pi.add_apply, add_zsmul, _root_.AddCircle.toCircle_add]

theorem piIntCircleAddChar_def (ξ : Fin d → _root_.AddCircle (1 : ℝ)) :
    (piIntCircleAddChar ξ : (Fin d → ℤ) → Circle) =
      fun x ↦ ∏ j : Fin d, _root_.AddCircle.toCircle (x j • ξ j) := by
  rfl

@[simp, grind =]
theorem piIntCircleAddChar_apply (ξ : Fin d → _root_.AddCircle (1 : ℝ)) (x : Fin d → ℤ) :
    piIntCircleAddChar ξ x = ∏ j : Fin d, _root_.AddCircle.toCircle (x j • ξ j) := by
  rfl

private lemma circle_coe_prod_fin {n : ℕ} (f : Fin n → Circle) :
    ((∏ j : Fin n, f j : Circle) : ℂ) = ∏ j : Fin n, (f j : ℂ) := by
  induction n with
  | zero => simp [Circle.coe_one]
  | succ n ih => rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Circle.coe_mul, ih]

/-- Coerced to $\mathbb{C}$, `piIntCircleAddChar ξ x` equals
$\prod_{j=1}^d \mathrm{fourier}_{x_j}(\xi_j)$. -/
theorem piIntCircleAddChar_coe_eq_prod_fourier (ξ : Fin d → _root_.AddCircle (1 : ℝ))
    (x : Fin d → ℤ) :
    (piIntCircleAddChar ξ x : ℂ) = ∏ j : Fin d, fourier (x j) (ξ j) := by
  rw [piIntCircleAddChar_apply, circle_coe_prod_fin]
  exact Finset.prod_congr rfl fun j _ ↦ (fourier_apply (T := (1 : ℝ))).symm

/-- Distinct torus frequencies in `Fin d → AddCircle (1 : ℝ)` induce distinct unitary characters on
`Fin d → ℤ`. -/
theorem piIntCircleAddChar_injective :
    Injective (piIntCircleAddChar :
      (Fin d → _root_.AddCircle (1 : ℝ)) → _root_.AddChar (Fin d → ℤ) Circle) := by
  intro ξ₁ ξ₂ h
  ext j
  let ej : Fin d → ℤ := fun k ↦ if k = j then 1 else 0
  have hj := congrArg (fun χ : _root_.AddChar (Fin d → ℤ) Circle ↦ χ ej) h
  simp only [piIntCircleAddChar_apply] at hj
  have hs : ∀ ξ : Fin d → _root_.AddCircle (1 : ℝ),
      (∏ k : Fin d, _root_.AddCircle.toCircle (ej k • ξ k)) =
        _root_.AddCircle.toCircle (ξ j) := fun ξ ↦ by
    rw [Finset.prod_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  rw [hs, hs] at hj
  exact _root_.AddCircle.injective_toCircle one_ne_zero hj

/-- Non-triviality witness: for $d \ge 1$, the unitary character group `AddChar (Fin d → ℤ) Circle`
is nontrivial. -/
scoped instance instNontrivialAddCharPiIntCircle [NeZero d] :
    Nontrivial (_root_.AddChar (Fin d → ℤ) Circle) := by
  refine ⟨1, piIntCircleAddChar (fun _ ↦ ((1 / 2 : ℝ) : _root_.AddCircle (1 : ℝ))), fun h ↦ ?_⟩
  have h0 := congrArg (fun χ : _root_.AddChar (Fin d → ℤ) Circle ↦
    χ (fun k ↦ if k = (0 : Fin d) then 1 else 0)) h
  have hs : (∏ k : Fin d, _root_.AddCircle.toCircle
      ((if k = (0 : Fin d) then (1 : ℤ) else 0) •
        ((1 / 2 : ℝ) : _root_.AddCircle (1 : ℝ)))) =
      _root_.AddCircle.toCircle ((1 / 2 : ℝ) : _root_.AddCircle (1 : ℝ)) := by
    rw [Finset.prod_eq_single (0 : Fin d)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  simp only [one_apply, piIntCircleAddChar_apply] at h0
  rw [hs, _root_.AddCircle.toCircle_apply_mk, div_one,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring] at h0
  exact Circle.exp_pi_ne_one h0.symm

end TorusIntPairing

end PaperLib.AddCircle

namespace PaperLib.AddChar

section BoxInflation

/-- The discrete integer cube
$[0, M)_{\mathbb{Z}}^d = \{k \in \mathbb{Z}^d : \forall j,\; 0 \le k_j < M\}$. -/
def intCubeIco (d M : ℕ) : Set (Fin d → ℤ) :=
  {k | ∀ j : Fin d, 0 ≤ k j ∧ k j < (M : ℤ)}

theorem intCubeIco_def (d M : ℕ) :
    intCubeIco d M = {k : Fin d → ℤ | ∀ j : Fin d, 0 ≤ k j ∧ k j < (M : ℤ)} := by
  rfl

@[grind =]
theorem mem_intCubeIco_iff {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ intCubeIco d M ↔ ∀ j : Fin d, 0 ≤ k j ∧ k j < (M : ℤ) := by
  rfl

private def finCubeMap (d M : ℕ) (u : Fin d → Fin M) : Fin d → ℤ :=
  fun j ↦ ((u j : ℕ) : ℤ)

private lemma finCubeMap_injective (d M : ℕ) : Injective (finCubeMap d M) := by
  intro u₁ u₂ h
  ext j
  exact Nat.cast_injective (R := ℤ) (congrFun h j)

private lemma range_finCubeMap (d M : ℕ) : Set.range (finCubeMap d M) = intCubeIco d M := by
  ext k
  simp only [Set.mem_range, mem_intCubeIco_iff]
  refine ⟨fun ⟨u, hu⟩ j ↦ ?_, fun hk ↦ ?_⟩
  · rw [← hu]
    exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (u j).isLt⟩
  · refine ⟨fun j ↦ ⟨Int.natAbs (k j), ?_⟩, funext fun j ↦ Int.natAbs_of_nonneg (hk j).1⟩
    have hlt := (hk j).2
    have hnn := (hk j).1
    omega

/-- Every discrete integer cube `intCubeIco d M` is finite. -/
theorem finite_intCubeIco (d M : ℕ) : (intCubeIco d M).Finite := by
  rw [← range_finCubeMap]
  exact Set.finite_range _

/-- `intCubeIco d M` has cardinality $M^d$. -/
@[simp]
theorem ncard_intCubeIco (d M : ℕ) : (intCubeIco d M).ncard = M ^ d := by
  rw [← range_finCubeMap, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (finCubeMap_injective d M), Nat.card_eq_fintype_card,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Scale-$M$ $q$-adic spatial box inflation
$\Omega_1(q, M, \Omega_0) = \{q k + \mathrm{val}(x_0) :
k \in [0, M)_{\mathbb{Z}}^d,\; x_0 \in \Omega_0\} \subseteq \mathbb{Z}^d$. -/
def boxInflateSet {d : ℕ} (q M : ℕ) (Ω₀ : Set (Fin d → ZMod q)) : Set (Fin d → ℤ) :=
  {x | ∃ k ∈ intCubeIco d M, ∃ x₀ ∈ Ω₀, x = fun j ↦ (q : ℤ) * k j + ((x₀ j).val : ℤ)}

theorem boxInflateSet_def {d : ℕ} (q M : ℕ) (Ω₀ : Set (Fin d → ZMod q)) :
    boxInflateSet q M Ω₀ =
      {x | ∃ k ∈ intCubeIco d M, ∃ x₀ ∈ Ω₀, x = fun j ↦ (q : ℤ) * k j + ((x₀ j).val : ℤ)} := by
  rfl

@[grind =]
theorem mem_boxInflateSet_iff {d q M : ℕ} {Ω₀ : Set (Fin d → ZMod q)} {x : Fin d → ℤ} :
    x ∈ boxInflateSet q M Ω₀ ↔
      ∃ k ∈ intCubeIco d M, ∃ x₀ ∈ Ω₀, x = fun j ↦ (q : ℤ) * k j + ((x₀ j).val : ℤ) := by
  rfl

/-- Scale-$M$ $q$-adic torus frequency inflation
$\Lambda_1(q, M, \Lambda_0) = \{\overline{(\ell + M\,\mathrm{val}(\xi_0))/(qM)} :
\ell \in [0, M)_{\mathbb{Z}}^d,\; \xi_0 \in \Lambda_0\} \subseteq (\mathbb{R}/\mathbb{Z})^d$. -/
def boxInflateTorusFreq {d : ℕ} (q M : ℕ) (Λ₀ : Set (Fin d → ZMod q)) :
    Set (Fin d → AddCircle (1 : ℝ)) :=
  {ξ | ∃ l ∈ intCubeIco d M, ∃ ξ₀ ∈ Λ₀,
    ξ = fun j ↦ (((l j : ℝ) + (M : ℝ) * ((ξ₀ j).val : ℝ)) / ((q * M : ℕ) : ℝ) :
      AddCircle (1 : ℝ))}

theorem boxInflateTorusFreq_def {d : ℕ} (q M : ℕ) (Λ₀ : Set (Fin d → ZMod q)) :
    boxInflateTorusFreq q M Λ₀ =
      {ξ | ∃ l ∈ intCubeIco d M, ∃ ξ₀ ∈ Λ₀,
        ξ = fun j ↦ (((l j : ℝ) + (M : ℝ) * ((ξ₀ j).val : ℝ)) / ((q * M : ℕ) : ℝ) :
          AddCircle (1 : ℝ))} := by
  rfl

@[grind =]
theorem mem_boxInflateTorusFreq_iff {d q M : ℕ} {Λ₀ : Set (Fin d → ZMod q)}
    {ξ : Fin d → AddCircle (1 : ℝ)} :
    ξ ∈ boxInflateTorusFreq q M Λ₀ ↔
      ∃ l ∈ intCubeIco d M, ∃ ξ₀ ∈ Λ₀,
        ξ = fun j ↦ (((l j : ℝ) + (M : ℝ) * ((ξ₀ j).val : ℝ)) / ((q * M : ℕ) : ℝ) :
          AddCircle (1 : ℝ)) := by
  rfl

/-- Every element of `boxInflateSet q M Ω₀` (for $q \ge 1$) lies inside `intCubeIco d (q * M)`. -/
theorem boxInflateSet_subset_intCubeIco {d q M : ℕ} [NeZero q] (Ω₀ : Set (Fin d → ZMod q)) :
    boxInflateSet q M Ω₀ ⊆ intCubeIco d (q * M) := by
  rintro x ⟨k, hk, x₀, -, rfl⟩ j
  have hkj := hk j
  have hval : (x₀ j).val < q := ZMod.val_lt (x₀ j)
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  constructor
  · exact add_nonneg (mul_nonneg hq.le hkj.1) (Nat.cast_nonneg _)
  · push_cast
    have hk_le : k j ≤ (M : ℤ) - 1 := by omega
    have hv_le : ((x₀ j).val : ℤ) ≤ (q : ℤ) - 1 := by omega
    calc (q : ℤ) * k j + ((x₀ j).val : ℤ)
        ≤ (q : ℤ) * ((M : ℤ) - 1) + ((q : ℤ) - 1) := by
          gcongr
      _ = (q : ℤ) * (M : ℤ) - 1 := by ring
      _ < (q : ℤ) * (M : ℤ) := by omega

private def boxPosParam {d q M : ℕ} (Ω₀ : Set (Fin d → ZMod q))
    (p : (Fin d → Fin M) × Ω₀) : Fin d → ℤ :=
  fun j ↦ (q : ℤ) * ((p.1 j : ℕ) : ℤ) + ((p.2.1 j).val : ℤ)

private lemma boxPosParam_injective {d q M : ℕ} [NeZero q] (Ω₀ : Set (Fin d → ZMod q)) :
    Injective (boxPosParam (M := M) Ω₀) := by
  rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ h
  have hcoord : ∀ j : Fin d, k₁ j = k₂ j ∧ x₁.1 j = x₂.1 j := fun j ↦ by
    have hj : (q : ℤ) * ((k₁ j : ℕ) : ℤ) + ((x₁.1 j).val : ℤ) =
        (q : ℤ) * ((k₂ j : ℕ) : ℤ) + ((x₂.1 j).val : ℤ) := congrFun h j
    have hnat : q * (k₁ j : ℕ) + (x₁.1 j).val = q * (k₂ j : ℕ) + (x₂.1 j).val := by
      exact_mod_cast hj
    have hv₁ : (x₁.1 j).val < q := ZMod.val_lt _
    have hv₂ : (x₂.1 j).val < q := ZMod.val_lt _
    have hq_pos : 0 < q := NeZero.pos q
    have hmod : (q * (k₁ j : ℕ) + (x₁.1 j).val) % q = (q * (k₂ j : ℕ) + (x₂.1 j).val) % q :=
      congrArg (· % q) hnat
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₂] at hmod
    have hdiv : (q * (k₁ j : ℕ) + (x₁.1 j).val) / q = (q * (k₂ j : ℕ) + (x₂.1 j).val) / q :=
      congrArg (· / q) hnat
    rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hv₁, add_zero,
      Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hv₂, add_zero] at hdiv
    exact ⟨Fin.ext hdiv, ZMod.val_injective q hmod⟩
  exact Prod.ext (funext fun j ↦ (hcoord j).1) (Subtype.ext (funext fun j ↦ (hcoord j).2))

private lemma range_boxPosParam {d q M : ℕ} (Ω₀ : Set (Fin d → ZMod q)) :
    Set.range (boxPosParam (M := M) Ω₀) = boxInflateSet q M Ω₀ := by
  ext x
  simp only [Set.mem_range, Prod.exists, Subtype.exists, mem_boxInflateSet_iff,
    ← range_finCubeMap]
  constructor
  · rintro ⟨k, x₀, hx₀, rfl⟩
    exact ⟨finCubeMap d M k, ⟨k, rfl⟩, x₀, hx₀, rfl⟩
  · rintro ⟨_, ⟨k, rfl⟩, x₀, hx₀, rfl⟩
    exact ⟨k, x₀, hx₀, rfl⟩

/-- `boxInflateSet q M Ω₀` is always finite. -/
theorem finite_boxInflateSet {d q M : ℕ} [NeZero q] (Ω₀ : Set (Fin d → ZMod q)) :
    (boxInflateSet q M Ω₀).Finite := by
  rw [← range_boxPosParam]
  exact Set.finite_range _

/-- If `Ω₀` is nonempty and $M \ge 1$, then `boxInflateSet q M Ω₀` is nonempty. -/
theorem nonempty_boxInflateSet {d q M : ℕ} (hM : 0 < M) {Ω₀ : Set (Fin d → ZMod q)}
    (hne : Ω₀.Nonempty) :
    (boxInflateSet q M Ω₀).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun j ↦ ((x₀ j).val : ℤ), fun _ ↦ 0, fun _ ↦ ⟨le_rfl, Nat.cast_pos.mpr hM⟩,
    x₀, hx₀, ?_⟩
  ext j; simp

/-- `boxInflateSet q M Ω₀` has cardinality $|\Omega_0|\,M^d$ for $q \ge 1$. -/
theorem ncard_boxInflateSet {d q M : ℕ} [NeZero q] (Ω₀ : Set (Fin d → ZMod q)) :
    (boxInflateSet q M Ω₀).ncard = Ω₀.ncard * M ^ d := by
  rw [← range_boxPosParam, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (boxPosParam_injective Ω₀), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Nat.card_coe_set_eq, mul_comm]

private def boxFreqParam {d q M : ℕ} (Λ₀ : Set (Fin d → ZMod q))
    (p : (Fin d → Fin M) × Λ₀) : Fin d → AddCircle (1 : ℝ) :=
  fun j ↦ (((p.1 j : ℕ) : ℝ) + (M : ℝ) * ((p.2.1 j).val : ℝ)) / ((q * M : ℕ) : ℝ)

private lemma boxFreqParam_injective {d q M : ℕ} [NeZero q] (hM : 0 < M)
    (Λ₀ : Set (Fin d → ZMod q)) :
    Injective (boxFreqParam (M := M) Λ₀) := by
  rintro ⟨l₁, ξ₁⟩ ⟨l₂, ξ₂⟩ h
  have hq_pos : 0 < q := NeZero.pos q
  have hqM_pos : (0 : ℝ) < (q * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hq_pos hM)
  have hmem_Ico : ∀ (r : Fin M) (z : ZMod q),
      (((r : ℕ) : ℝ) + (M : ℝ) * (z.val : ℝ)) / ((q * M : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    intro r z
    have hr : (r : ℕ) < M := r.isLt
    have hz : z.val < q := ZMod.val_lt z
    have hlt_nat : (r : ℕ) + M * z.val < q * M := by
      calc (r : ℕ) + M * z.val
          < M + M * z.val := Nat.add_lt_add_right hr _
        _ = M * (z.val + 1) := by ring
        _ ≤ M * q := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hz)
        _ = q * M := Nat.mul_comm M q
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one hqM_pos]
    exact_mod_cast hlt_nat
  have hcoord : ∀ j : Fin d, l₁ j = l₂ j ∧ ξ₁.1 j = ξ₂.1 j := fun j ↦ by
    have hj : ((((l₁ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₁.1 j).val : ℝ)) / ((q * M : ℕ) : ℝ) :
        AddCircle (1 : ℝ)) =
        ((((l₂ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₂.1 j).val : ℝ)) / ((q * M : ℕ) : ℝ) :
        AddCircle (1 : ℝ)) := congrFun h j
    have hreal : (((l₁ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₁.1 j).val : ℝ)) / ((q * M : ℕ) : ℝ) =
        (((l₂ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₂.1 j).val : ℝ)) / ((q * M : ℕ) : ℝ) := by
      have h1 := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ))
        (hmem_Ico (l₁ j) (ξ₁.1 j))
      have h2 := AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ))
        (hmem_Ico (l₂ j) (ξ₂.1 j))
      rw [← h1, ← h2, hj]
    have hnum : ((l₁ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₁.1 j).val : ℝ) =
        ((l₂ j : ℕ) : ℝ) + (M : ℝ) * ((ξ₂.1 j).val : ℝ) :=
      (div_left_inj₀ hqM_pos.ne').mp hreal
    have hnat : (l₁ j : ℕ) + M * (ξ₁.1 j).val = (l₂ j : ℕ) + M * (ξ₂.1 j).val := by
      exact_mod_cast hnum
    have hmod : ((l₁ j : ℕ) + M * (ξ₁.1 j).val) % M = ((l₂ j : ℕ) + M * (ξ₂.1 j).val) % M :=
      congrArg (· % M) hnat
    rw [add_comm (l₁ j : ℕ), Nat.mul_add_mod, Nat.mod_eq_of_lt (l₁ j).isLt,
      add_comm (l₂ j : ℕ), Nat.mul_add_mod, Nat.mod_eq_of_lt (l₂ j).isLt] at hmod
    have hdiv : ((l₁ j : ℕ) + M * (ξ₁.1 j).val) / M = ((l₂ j : ℕ) + M * (ξ₂.1 j).val) / M :=
      congrArg (· / M) hnat
    rw [add_comm (l₁ j : ℕ), Nat.mul_add_div hM, Nat.div_eq_of_lt (l₁ j).isLt, add_zero,
      add_comm (l₂ j : ℕ), Nat.mul_add_div hM, Nat.div_eq_of_lt (l₂ j).isLt, add_zero] at hdiv
    exact ⟨Fin.ext hmod, ZMod.val_injective q hdiv⟩
  exact Prod.ext (funext fun j ↦ (hcoord j).1) (Subtype.ext (funext fun j ↦ (hcoord j).2))

private lemma range_boxFreqParam {d q M : ℕ} (Λ₀ : Set (Fin d → ZMod q)) :
    Set.range (boxFreqParam (M := M) Λ₀) = boxInflateTorusFreq q M Λ₀ := by
  ext ξ
  simp only [Set.mem_range, Prod.exists, Subtype.exists, mem_boxInflateTorusFreq_iff,
    ← range_finCubeMap]
  constructor
  · rintro ⟨l, ξ₀, hξ₀, rfl⟩
    exact ⟨finCubeMap d M l, ⟨l, rfl⟩, ξ₀, hξ₀, by ext j; simp [boxFreqParam, finCubeMap]⟩
  · rintro ⟨_, ⟨l, rfl⟩, ξ₀, hξ₀, rfl⟩
    exact ⟨l, ξ₀, hξ₀, by ext j; simp [boxFreqParam, finCubeMap]⟩

/-- `boxInflateTorusFreq q M Λ₀` is always finite. -/
theorem finite_boxInflateTorusFreq {d q M : ℕ} [NeZero q] (Λ₀ : Set (Fin d → ZMod q)) :
    (boxInflateTorusFreq q M Λ₀).Finite := by
  rw [← range_boxFreqParam]
  exact Set.finite_range _

/-- `boxInflateTorusFreq q M Λ₀` has cardinality $|\Lambda_0|\,M^d$ for $q, M \ge 1$. -/
theorem ncard_boxInflateTorusFreq {d q M : ℕ} [NeZero q] (hM : 0 < M)
    (Λ₀ : Set (Fin d → ZMod q)) :
    (boxInflateTorusFreq q M Λ₀).ncard = Λ₀.ncard * M ^ d := by
  rw [← range_boxFreqParam, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (boxFreqParam_injective hM Λ₀), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Nat.card_coe_set_eq, mul_comm]

private lemma sum_exp_int_div_eq_zero {M : ℕ} (hM : 0 < M) {s : ℤ} (hs0 : s ≠ 0)
    (hslt : |s| < (M : ℤ)) :
    ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((r : ℕ) : ℂ) / M) = 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / M)
  have hw_pow : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (r : ℂ) / M) = w ^ r := fun r ↦ by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hw_ne : w ≠ 1 := by
    intro hw1
    dsimp only [w] at hw1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / M =
        (((2 * Real.pi * (s : ℝ) / M : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_eq_one_iff] at hw1
    obtain ⟨m, hm⟩ := hw1
    have hIm := mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hm :
      ((2 * Real.pi * (s : ℝ) / M : ℝ) : ℂ) * Complex.I =
        ((m : ℂ) * (2 * Real.pi)) * Complex.I)
    have hreal : 2 * Real.pi * (s : ℝ) / (M : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hIm
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsm : (s : ℝ) = (m : ℝ) * (M : ℝ) := by
      have hmul : (2 * Real.pi * (s : ℝ) / (M : ℝ)) * (M : ℝ) =
          ((m : ℝ) * (2 * Real.pi)) * (M : ℝ) := congrArg (· * (M : ℝ)) hreal
      rw [div_mul_cancel₀ _ hM_ne] at hmul
      exact mul_left_cancel₀ h2pi_ne (by linarith)
    have hs_int : s = m * (M : ℤ) := by exact_mod_cast hsm
    have hm0 : m = 0 := by
      by_contra hm_ne
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      have habs : (M : ℤ) ≤ |s| := by
        rw [hs_int, abs_mul, abs_of_nonneg (a := (M : ℤ)) (Nat.cast_nonneg M)]
        nlinarith
      omega
    exact hs0 (by rw [hs_int, hm0, zero_mul])
  have hwM : w ^ M = 1 := by
    rw [← hw_pow M, show 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (M : ℂ) / (M : ℂ) =
      (s : ℂ) * (2 * Real.pi * Complex.I) by
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I s
  simp_rw [hw_pow]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ w ^ r), geom_sum_eq hw_ne, hwM, sub_self, zero_div]

private lemma star_piIntCircleAddChar_mul_boxInflate {d q M : ℕ} [NeZero q] (hM : 0 < M)
    {Ω₀ Λ₀ : Set (Fin d → ZMod q)} (l l' : Fin d → Fin M) (ξ₀ ξ'₀ : Λ₀)
    (k : Fin d → Fin M) (x₀ : Ω₀) :
    star (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l', ξ'₀))
        (boxPosParam Ω₀ (k, x₀)) : ℂ) *
      (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l, ξ₀))
        (boxPosParam Ω₀ (k, x₀)) : ℂ) =
    (∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
        (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * ((k j : ℕ) : ℂ) / M)) *
    ((∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
        (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * (((x₀.1 j).val : ℕ) : ℂ) / (q * M))) *
      (star (Complex.exp (2 * Real.pi * Complex.I *
          (((∑ j : Fin d, ξ'₀.1 j * x₀.1 j).val : ℕ) : ℂ) / q)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((∑ j : Fin d, ξ₀.1 j * x₀.1 j).val : ℕ) : ℂ) / q))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let expZMod := fun (ξa x : Fin d → ZMod q) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((∑ j : Fin d, ξa j * x j).val : ℕ) : ℂ) / q)
  change _ = _ * (_ * (star (expZMod ξ'₀.1 x₀.1) * expZMod ξ₀.1 x₀.1))
  rw [PaperLib.AddCircle.piIntCircleAddChar_coe_eq_prod_fourier,
    PaperLib.AddCircle.piIntCircleAddChar_coe_eq_prod_fourier, Complex.star_def, map_prod,
    ← Complex.star_def, ← Finset.prod_mul_distrib]
  have hfactor3 : star (expZMod ξ'₀.1 x₀.1) * expZMod ξ₀.1 x₀.1 =
      ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
        ((((ξ₀.1 j).val : ℕ) : ℂ) - (((ξ'₀.1 j).val : ℕ) : ℂ)) *
          (((x₀.1 j).val : ℕ) : ℂ) / q) := by
    have hz : ∀ ξa : Fin d → ZMod q, expZMod ξa x₀.1 =
        ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((ξa j).val : ℕ) : ℂ) * (((x₀.1 j).val : ℕ) : ℂ) / q) := fun ξa ↦ by
      dsimp only [expZMod]
      rw [← ZMod.toCircle_apply, ← Complex.exp_sum]
      have heq_z : (∑ j : Fin d, ξa j * x₀.1 j) =
          ((∑ j : Fin d, ((ξa j).val : ℤ) * ((x₀.1 j).val : ℤ) : ℤ) : ZMod q) := by
        push_cast; simp
      rw [heq_z, ZMod.toCircle_intCast]
      congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hz ξ'₀.1, hz ξ₀.1, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hfactor3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [boxPosParam, boxFreqParam]
  rw [Complex.star_def, ← fourier_neg, fourier_coe_apply,
    fourier_coe_apply, Complex.ofReal_one, div_one, div_one,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  let m_int : ℤ := (((ξ₀.1 j).val : ℤ) - ((ξ'₀.1 j).val : ℤ)) * ((k j : ℕ) : ℤ)
  have hexp_eq :
      2 * (Real.pi : ℂ) * Complex.I * (-(((q : ℤ) * ((k j : ℕ) : ℤ) +
          ((x₀.1 j).val : ℤ) : ℤ) : ℂ)) *
        ((((((l' j : ℕ) : ℝ) + (M : ℝ) * ((ξ'₀.1 j).val : ℝ)) /
          ((q * M : ℕ) : ℝ) : ℝ) : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * ((((q : ℤ) * ((k j : ℕ) : ℤ) +
          ((x₀.1 j).val : ℤ) : ℤ) : ℂ)) *
        ((((((l j : ℕ) : ℝ) + (M : ℝ) * ((ξ₀.1 j).val : ℝ)) /
          ((q * M : ℕ) : ℝ) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) *
          ((k j : ℕ) : ℂ) / M +
        (2 * Real.pi * Complex.I * (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) *
          (((x₀.1 j).val : ℕ) : ℂ) / (q * M) +
          2 * Real.pi * Complex.I *
            ((((ξ₀.1 j).val : ℕ) : ℂ) - (((ξ'₀.1 j).val : ℕ) : ℂ)) *
              (((x₀.1 j).val : ℕ) : ℂ) / q)) +
      (m_int : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [m_int]
    push_cast
    field_simp
    ring
  rw [Int.cast_neg, hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Scale-$M$ $q$-adic box inflation of spectral pairs**: if $(\Omega_0, \Lambda_0)$ is a
discrete spectral pair on `Fin d → ZMod q`, then
`(boxInflateSet q M Ω₀, boxInflateTorusFreq q M Λ₀)` is a discrete spectral pair on
`Fin d → ℤ` of cardinality $|\Omega_0|\,M^d$. -/
theorem isDiscreteSpectralPair_boxInflateSet {d q M : ℕ} [NeZero q] (hM : 0 < M)
    {Ω₀ Λ₀ : Set (Fin d → ZMod q)}
    (h : IsDiscreteSpectralPair Ω₀ (PaperLib.ZMod.piCircleAddChar '' Λ₀)) :
    IsDiscreteSpectralPair (boxInflateSet q M Ω₀)
      (PaperLib.AddCircle.piIntCircleAddChar '' boxInflateTorusFreq q M Λ₀) := by
  classical
  have hΩ₀ : Ω₀.Finite := Set.toFinite Ω₀
  have hne₀ : Ω₀.Nonempty := h.nonempty
  have hΛ₀_img : (PaperLib.ZMod.piCircleAddChar '' Λ₀).Finite := Set.toFinite _
  obtain ⟨hncard₀, horth₀⟩ :=
    (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ₀ hne₀ hΛ₀_img).mp h
  have hncardΛ₀ : Λ₀.ncard = Ω₀.ncard := by
    rwa [Set.ncard_image_of_injective Λ₀ PaperLib.ZMod.piCircleAddChar_injective] at hncard₀
  let Ω₁ := boxInflateSet q M Ω₀
  let Λ₁ := PaperLib.AddCircle.piIntCircleAddChar '' boxInflateTorusFreq q M Λ₀
  have hΩ₁ : Ω₁.Finite := finite_boxInflateSet Ω₀
  have hne₁ : Ω₁.Nonempty := nonempty_boxInflateSet hM hne₀
  have hΛ₁ : Λ₁.Finite := (finite_boxInflateTorusFreq Λ₀).image _
  have hncardΩ₁ : Ω₁.ncard = Ω₀.ncard * M ^ d := ncard_boxInflateSet Ω₀
  have hncardΛ₁ : Λ₁.ncard = Ω₀.ncard * M ^ d := by
    dsimp only [Λ₁]
    rw [Set.ncard_image_of_injective _ PaperLib.AddCircle.piIntCircleAddChar_injective,
      ncard_boxInflateTorusFreq hM, hncardΛ₀]
  refine (isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ₁ hne₁ hΛ₁).mpr
    ⟨hncardΛ₁.trans hncardΩ₁.symm, ?_⟩
  rintro _ ⟨_, hξ'_mem, rfl⟩ _ ⟨_, hξ_mem, rfl⟩ hne_char
  rw [← range_boxFreqParam] at hξ'_mem hξ_mem
  obtain ⟨⟨l', ξ'₀, hξ'₀⟩, rfl⟩ := hξ'_mem
  obtain ⟨⟨l, ξ₀, hξ₀⟩, rfl⟩ := hξ_mem
  have hne_pair : l ≠ l' ∨ ξ₀ ≠ ξ'₀ := by
    by_contra hnot; push Not at hnot
    apply hne_char
    have hp_eq : ((l', (⟨ξ'₀, hξ'₀⟩ : Λ₀)) : (Fin d → Fin M) × Λ₀) = (l, ⟨ξ₀, hξ₀⟩) :=
      Prod.ext hnot.1.symm (Subtype.ext hnot.2.symm)
    rw [hp_eq]
  have : Finite Ω₀ := hΩ₀.to_subtype
  cases nonempty_fintype Ω₀
  let embPos : ((Fin d → Fin M) × Ω₀) ↪ (Fin d → ℤ) :=
    ⟨boxPosParam Ω₀, boxPosParam_injective Ω₀⟩
  have htf₁ : hΩ₁.toFinset = (Finset.univ : Finset ((Fin d → Fin M) × Ω₀)).map embPos := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and]
    change x ∈ boxInflateSet q M Ω₀ ↔ x ∈ Set.range (boxPosParam Ω₀)
    rw [range_boxPosParam]
  rw [htf₁, Finset.sum_map]
  let expZMod := fun (ξa x : Fin d → ZMod q) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((∑ j : Fin d, ξa j * x j).val : ℕ) : ℂ) / q)
  have hterm : ∀ (k : Fin d → Fin M) (x₀ : Ω₀),
      star (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l', ⟨ξ'₀, hξ'₀⟩))
          (embPos (k, x₀)) : ℂ) *
        (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l, ⟨ξ₀, hξ₀⟩))
          (embPos (k, x₀)) : ℂ) =
      (∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * ((k j : ℕ) : ℂ) / M)) *
      ((∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * (((x₀.1 j).val : ℕ) : ℂ) / (q * M))) *
        (star (expZMod ξ'₀ x₀.1) * expZMod ξ₀ x₀.1)) := fun k x₀ ↦
    star_piIntCircleAddChar_mul_boxInflate hM l l' ⟨ξ₀, hξ₀⟩ ⟨ξ'₀, hξ'₀⟩ k x₀
  change ∑ p : (Fin d → Fin M) × Ω₀, _ = 0
  rw [Fintype.sum_prod_type]
  have hsum_prod : (∑ k : Fin d → Fin M, ∑ x₀ : Ω₀,
        star (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l', ⟨ξ'₀, hξ'₀⟩))
            (embPos (k, x₀)) : ℂ) *
          (PaperLib.AddCircle.piIntCircleAddChar (boxFreqParam Λ₀ (l, ⟨ξ₀, hξ₀⟩))
            (embPos (k, x₀)) : ℂ)) =
      (∑ k : Fin d → Fin M, ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * ((k j : ℕ) : ℂ) / M)) *
      (∑ x₀ : Ω₀, (∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * (((x₀.1 j).val : ℕ) : ℂ) / (q * M))) *
        (star (expZMod ξ'₀ x₀.1) * expZMod ξ₀ x₀.1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₀ _ ↦ hterm k x₀
  rw [hsum_prod]
  by_cases hl : l = l'
  · subst hl
    have hne_ξ : ξ₀ ≠ ξ'₀ := hne_pair.resolve_left (by simp)
    simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Finset.prod_const_one, one_mul]
    have ho := horth₀ (PaperLib.ZMod.piCircleAddChar ξ'₀) ⟨ξ'₀, hξ'₀, rfl⟩
      (PaperLib.ZMod.piCircleAddChar ξ₀) ⟨ξ₀, hξ₀, rfl⟩
      (fun h ↦ hne_ξ (PaperLib.ZMod.piCircleAddChar_injective h.symm))
    have htf₀ : hΩ₀.toFinset =
        (Finset.univ : Finset Ω₀).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y; simp
    rw [htf₀, Finset.sum_map] at ho
    have hexp_congr : (∑ x₀ : Ω₀, star (expZMod ξ'₀ x₀.1) * expZMod ξ₀ x₀.1) =
        ∑ x₀ : Ω₀,
          star (PaperLib.ZMod.piCircleAddChar ξ'₀
              (({ toFun := Subtype.val, inj' := Subtype.val_injective } : Ω₀ ↪ _) x₀) : ℂ) *
            (PaperLib.ZMod.piCircleAddChar ξ₀
              (({ toFun := Subtype.val, inj' := Subtype.val_injective } : Ω₀ ↪ _) x₀) : ℂ) :=
      Finset.sum_congr rfl fun x₀ _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk, expZMod]
        rw [← PaperLib.ZMod.piCircleAddChar_coe_eq_exp,
          ← PaperLib.ZMod.piCircleAddChar_coe_eq_exp]
    rw [hexp_congr, ho, mul_zero]
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, l j ≠ l' j := Function.ne_iff.mp hl
    have hprod_sum : (∑ k : Fin d → Fin M, ∏ j : Fin d,
        Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * ((k j : ℕ) : ℂ) / M)) = 0 := by
      rw [← Fintype.prod_sum (fun (j : Fin d) (r : Fin M) ↦
        Complex.exp (2 * Real.pi * Complex.I *
          (((l j : ℕ) : ℂ) - ((l' j : ℕ) : ℂ)) * ((r : ℕ) : ℂ) / M))]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      let s : ℤ := ((l j₀ : ℕ) : ℤ) - ((l' j₀ : ℕ) : ℤ)
      have hs0 : s ≠ 0 := sub_ne_zero.mpr fun heq ↦ hj₀ (Fin.ext (Int.ofNat.inj heq))
      have hslt : |s| < (M : ℤ) := by
        have h1 : (l j₀ : ℕ) < M := (l j₀).isLt
        have h2 : (l' j₀ : ℕ) < M := (l' j₀).isLt
        dsimp only [s]; rw [abs_lt]; constructor <;> omega
      simpa [s, Int.cast_sub, Int.cast_natCast] using sum_exp_int_div_eq_zero hM hs0 hslt
    rw [hprod_sum, zero_mul]

end BoxInflation

end PaperLib.AddChar
