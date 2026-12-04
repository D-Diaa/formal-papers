module

public import PaperLib.Computability.KolmogorovComplexity.Invariance

/-!
# Subadditivity, Logarithmic Upper Bounds, and Randomness-Deficiency Comparison

This module establishes the standard subadditivity and logarithmic upper bounds for prefix-free
Kolmogorov complexity $K$, together with the truncating-difference bound on
$K(n \mathbin{\dot{-}} d)$ and the randomness-deficiency comparison between plain Kolmogorov
complexity $C$ and prefix-free Kolmogorov complexity $K$ over binary words `List Bool`:

- Subadditivity of conditional and unconditional prefix-free Kolmogorov complexity under any
  primitive recursive binary operation `f : List Bool × List Bool → List Bool`
  (`Computability.prefixComplexityCond_map₂_le`, `Computability.prefixComplexity_map₂_le`),
  specializing to word concatenation (`Computability.prefixComplexity_append_le`) and
  self-delimiting pairing (`Computability.prefixComplexity_pairStrings_le`).
- Length-delimited upper bounds comparing $K(x \mid y)$ and $K(x)$ against $|x| + K(|x| \mid y)$
  (`Computability.prefixComplexityCond_le_length_add_prefixComplexityNatCond`,
  `Computability.prefixComplexity_le_length_add_prefixComplexityNat`,
  `Computability.asymptoticLe_prefixComplexity_length_add_prefixComplexityNat`) and against
  $C(x \mid y) + K(C(x \mid y) \mid y)$
  (`Computability.prefixComplexityCond_le_plainComplexityCond_add`,
  `Computability.prefixComplexity_le_plainComplexity_add_prefixComplexityNat`,
  `Computability.asymptoticLe_prefixComplexity_plainComplexity_add_prefixComplexityNat`).
- Binary bit-length and logarithmic upper bounds $K(n) \le 2\,|\mathrm{bits}(n)| + c$,
  $K(n) \le^+ 2\lfloor \log_2 n \rfloor$, and $K(x) \le^+ |x| + 2\lfloor \log_2 |x| \rfloor$
  (`Computability.prefixComplexityNat_le_two_mul_length_bits`,
  `Computability.prefixComplexityNat_le_two_log`,
  `Computability.asymptoticLe_prefixComplexityNat_two_log`,
  `Computability.prefixComplexity_le_length_add_two_log`,
  `Computability.asymptoticLe_prefixComplexity_length_add_two_log`).
- The truncating-difference estimate $K(n \mathbin{\dot{-}} d) \le K(n) + 2\,|\mathrm{bits}(d)| + c$
  (`Computability.prefixComplexityNat_sub_le`) and the natural-number and real-valued comparisons
  bounding the plain randomness deficiency $|x| - C(x)$ by twice the prefix-free randomness
  deficiency $2(|x| + K(|x|) - K(x))$ up to an additive constant
  (`Computability.length_sub_plainComplexity_add_two_mul_prefixComplexity_le`,
  `Computability.length_sub_plainComplexity_le_two_mul`,
  `Computability.asymptoticLe_length_sub_plainComplexity`).

## Main declarations

- `Computability.prefixComplexityCond_map₂_le`, `Computability.prefixComplexity_map₂_le`,
  `Computability.prefixComplexity_append_le`, `Computability.prefixComplexity_pairStrings_le`:
  subadditivity of prefix-free Kolmogorov complexity under primitive recursive binary operations,
  concatenation, and self-delimiting pairing.
- `Computability.prefixComplexityCond_le_length_add_prefixComplexityNatCond`,
  `Computability.prefixComplexity_le_length_add_prefixComplexityNat`,
  `Computability.asymptoticLe_prefixComplexity_length_add_prefixComplexityNat`,
  `Computability.prefixComplexityCond_le_plainComplexityCond_add`,
  `Computability.prefixComplexity_le_plainComplexity_add_prefixComplexityNat`,
  `Computability.asymptoticLe_prefixComplexity_plainComplexity_add_prefixComplexityNat`:
  length-delimited upper bounds via word length and plain Kolmogorov complexity.
- `Computability.prefixComplexityNat_le_two_mul_length_bits`,
  `Computability.prefixComplexityNat_le_two_log`,
  `Computability.asymptoticLe_prefixComplexityNat_two_log`,
  `Computability.prefixComplexity_le_length_add_two_log`,
  `Computability.asymptoticLe_prefixComplexity_length_add_two_log`: binary bit-length and
  logarithmic upper bounds on $K(n)$ and $K(x)$.
- `Computability.prefixComplexityNat_sub_le`,
  `Computability.length_sub_plainComplexity_add_two_mul_prefixComplexity_le`,
  `Computability.length_sub_plainComplexity_le_two_mul`,
  `Computability.asymptoticLe_length_sub_plainComplexity`: truncating-difference bound and
  randomness-deficiency comparison between $C$ and $K$.
-/

@[expose] public section

namespace Computability

open scoped KolmogorovComplexity

section StandardUpperBounds

/-- Subadditivity of conditional prefix-free Kolmogorov complexity under any primitive recursive
binary operation `f : List Bool × List Bool → List Bool`: there exists a uniform constant `c : ℕ`
such that $K(f(x, z) \mid y) \le K(x \mid y) + K(z \mid y) + c$ for all binary words `x`, `z`, and
`y`. -/
theorem prefixComplexityCond_map₂_le {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    ∃ c : ℕ, ∀ x z y : List Bool,
      prefixComplexityCond (f (x, z)) y ≤
        prefixComplexityCond x y + prefixComplexityCond z y + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_seqPrefixMachine univPrefixCode univPrefixCode hf)
  refine ⟨c, fun x z y ↦ ?_⟩
  obtain ⟨p₁, hlen₁, hx⟩ := exists_prog_prefixComplexityCond x y
  obtain ⟨p₂, hlen₂, hz⟩ := exists_prog_prefixComplexityCond z y
  rw [← evalPrefixCode_univPrefixCode] at hx hz
  have hmem := mem_seqPrefixMachine_of_mem (f := f) hx hz
  have hle := hc (p₁ ++ p₂) (f (x, z)) y hmem
  rw [List.length_append, hlen₁, hlen₂] at hle
  exact hle

/-- Subadditivity of unconditional prefix-free Kolmogorov complexity under any primitive recursive
binary operation `f : List Bool × List Bool → List Bool`: there exists a uniform constant `c : ℕ`
such that $K(f(x, y)) \le K(x) + K(y) + c$ for all binary words `x` and `y`. -/
theorem prefixComplexity_map₂_le {f : List Bool × List Bool → List Bool} (hf : Primrec f) :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity (f (x, y)) ≤ prefixComplexity x + prefixComplexity y + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_map₂_le hf
  exact ⟨c, fun x y ↦ by simpa using hc x y []⟩

/-- Subadditivity of unconditional prefix-free Kolmogorov complexity under word concatenation: there
exists a uniform constant `c : ℕ` such that $K(x y) \le K(x) + K(y) + c$ for all binary words `x`
and `y`. -/
theorem prefixComplexity_append_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity (x ++ y) ≤ prefixComplexity x + prefixComplexity y + c :=
  prefixComplexity_map₂_le (Primrec.list_append.comp Primrec.fst Primrec.snd)

/-- Subadditivity of unconditional prefix-free Kolmogorov complexity under self-delimiting pairing
`Computability.pairStrings`: there exists a uniform constant `c : ℕ` such that
$K(\langle x, y \rangle_{\mathrm{sd}}) \le K(x) + K(y) + c$ for all binary words `x` and `y`. -/
theorem prefixComplexity_pairStrings_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity (pairStrings x y) ≤ prefixComplexity x + prefixComplexity y + c :=
  prefixComplexity_map₂_le primrec_pairStrings

/-- Conditional prefix-free Kolmogorov complexity is bounded above by word length plus conditional
prefix-free Kolmogorov complexity of the word length up to a uniform additive constant: there exists
`c : ℕ` such that $K(x \mid y) \le |x| + K(|x| \mid y) + c$ for all binary words `x` and `y`. -/
theorem prefixComplexityCond_le_length_add_prefixComplexityNatCond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexityCond x y ≤ x.length + prefixComplexityNatCond x.length y + c := by
  obtain ⟨cId, hcId⟩ := exists_evalPlainCode_eq isPlainMachine_fst
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_prefixLenPlainMachine univPrefixCode cId)
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := exists_prog_prefixComplexityCond (natAsString x.length) y
  rw [← evalPrefixCode_univPrefixCode] at hq
  have hr : x ∈ evalPlainCode cId x y := by rw [hcId]; exact Part.mem_some x
  have hmem := mem_prefixLenPlainMachine_of_mem hq (length_natAsString x.length).symm hr
  have hle := hc (q ++ x) x y hmem
  rw [List.length_append, hqlen, ← prefixComplexityNatCond_def] at hle
  omega

/-- Unconditional prefix-free Kolmogorov complexity is bounded above by word length plus prefix-free
Kolmogorov complexity of the word length up to a uniform additive constant: there exists `c : ℕ`
such that $K(x) \le |x| + K(|x|) + c$ for every binary word `x`. -/
theorem prefixComplexity_le_length_add_prefixComplexityNat :
    ∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤ x.length + prefixComplexityNat x.length + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_length_add_prefixComplexityNatCond
  exact ⟨c, fun x ↦ by simpa using hc x []⟩

/-- Unconditional prefix-free Kolmogorov complexity is asymptotically bounded above by word length
plus prefix-free Kolmogorov complexity of the word length ($K(x) \le^+ |x| + K(|x|)$). -/
theorem asymptoticLe_prefixComplexity_length_add_prefixComplexityNat :
    prefixComplexity ≤⁺ fun x : List Bool ↦ x.length + prefixComplexityNat x.length :=
  asymptoticLe_iff.mpr prefixComplexity_le_length_add_prefixComplexityNat

/-- Conditional prefix-free Kolmogorov complexity is bounded above by conditional plain Kolmogorov
complexity plus the conditional prefix-free Kolmogorov complexity of that plain complexity up to a
uniform additive constant: there exists `c : ℕ` such that
$K(x \mid y) \le C(x \mid y) + K(C(x \mid y) \mid y) + c$ for all binary words `x` and `y`. -/
theorem prefixComplexityCond_le_plainComplexityCond_add :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexityCond x y ≤
        plainComplexityCond x y + prefixComplexityNatCond (plainComplexityCond x y) y + c := by
  obtain ⟨cP, hcP⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_prefixLenPlainMachine univPrefixCode cP)
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_plainComplexityCond x y
  obtain ⟨q, hqlen, hq⟩ := exists_prog_prefixComplexityCond (natAsString p.length) y
  rw [← evalPrefixCode_univPrefixCode] at hq
  rw [← hcP] at hp
  have hmem := mem_prefixLenPlainMachine_of_mem hq (length_natAsString p.length).symm hp
  have hle := hc (q ++ p) x y hmem
  rw [List.length_append, hqlen, hplen, ← prefixComplexityNatCond_def] at hle
  omega

/-- Unconditional prefix-free Kolmogorov complexity is bounded above by plain Kolmogorov complexity
plus the prefix-free Kolmogorov complexity of that plain complexity up to a uniform additive
constant: there exists `c : ℕ` such that $K(x) \le C(x) + K(C(x)) + c$ for every binary word `x`. -/
theorem prefixComplexity_le_plainComplexity_add_prefixComplexityNat :
    ∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤
        plainComplexity x + prefixComplexityNat (plainComplexity x) + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_plainComplexityCond_add
  exact ⟨c, fun x ↦ by simpa using hc x []⟩

/-- Unconditional prefix-free Kolmogorov complexity is asymptotically bounded above by plain
Kolmogorov complexity plus the prefix-free Kolmogorov complexity of that plain complexity
($K(x) \le^+ C(x) + K(C(x))$). -/
theorem asymptoticLe_prefixComplexity_plainComplexity_add_prefixComplexityNat :
    prefixComplexity ≤⁺
      fun x : List Bool ↦ plainComplexity x + prefixComplexityNat (plainComplexity x) :=
  asymptoticLe_iff.mpr prefixComplexity_le_plainComplexity_add_prefixComplexityNat

/-- Prefix-free Kolmogorov complexity of `n : ℕ` is bounded above by twice the binary bit-length
`n.bits.length` up to a uniform additive constant (where `(0 : ℕ).bits = []` has length `0`): there
exists `c : ℕ` such that $K(n) \le 2\,|\mathrm{bits}(n)| + c$ for every `n : ℕ`. -/
theorem prefixComplexityNat_le_two_mul_length_bits :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityNat n ≤ 2 * n.bits.length + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_selfDelimMachine
  have hf : Computable (fun s : List Bool ↦ natAsString (ofBits s)) :=
    (primrec_natAsString.comp primrec_ofBits).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_map_le hf
  refine ⟨c₁ + 1 + c₂, fun n ↦ ?_⟩
  have h₁ : prefixComplexity n.bits ≤ 2 * n.bits.length + 1 + c₁ := by
    simpa using hc₁ (selfDelim n.bits) n.bits (by simp)
  have h₂ : prefixComplexityNat n ≤ prefixComplexity n.bits + c₂ := by
    rw [prefixComplexityNat_def]
    simpa using hc₂ n.bits
  omega

/-- Logarithmic upper bound on the prefix-free Kolmogorov complexity of `n : ℕ` (under the standard
convention `Nat.log2 0 = 0`): there exists `c : ℕ` such that
$K(n) \le 2\lfloor \log_2 n \rfloor + c$ for every `n : ℕ`. -/
theorem prefixComplexityNat_le_two_log :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityNat n ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := prefixComplexityNat_le_two_mul_length_bits
  refine ⟨c + 2, fun n ↦ ?_⟩
  have h₁ := hc n
  have h₂ := length_bits_le_log2_add_one n
  omega

/-- Prefix-free Kolmogorov complexity on `ℕ` is asymptotically bounded above by twice `Nat.log2`
($K(n) \le^+ 2\lfloor \log_2 n \rfloor$, under the standard convention `Nat.log2 0 = 0`). -/
theorem asymptoticLe_prefixComplexityNat_two_log :
    prefixComplexityNat ≤⁺ fun n : ℕ ↦ 2 * Nat.log2 n :=
  asymptoticLe_iff.mpr prefixComplexityNat_le_two_log

/-- Logarithmic upper bound on the unconditional prefix-free Kolmogorov complexity of a binary word
`x : List Bool` (under the standard convention `Nat.log2 0 = 0` for `x = []`): there exists `c : ℕ`
such that $K(x) \le |x| + 2\lfloor \log_2 |x| \rfloor + c$ for every binary word `x`. -/
theorem prefixComplexity_le_length_add_two_log :
    ∃ c : ℕ, ∀ x : List Bool,
      prefixComplexity x ≤ x.length + 2 * Nat.log2 x.length + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_length_add_prefixComplexityNat
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨c₁ + c₂, fun x ↦ ?_⟩
  have h₁ := hc₁ x
  have h₂ := hc₂ x.length
  omega

/-- Unconditional prefix-free Kolmogorov complexity of a binary word `x` is asymptotically bounded
above by `x.length + 2 * Nat.log2 x.length` ($K(x) \le^+ |x| + 2\lfloor \log_2 |x| \rfloor$, under
the standard convention `Nat.log2 0 = 0`). -/
theorem asymptoticLe_prefixComplexity_length_add_two_log :
    prefixComplexity ≤⁺ fun x : List Bool ↦ x.length + 2 * Nat.log2 x.length :=
  asymptoticLe_iff.mpr prefixComplexity_le_length_add_two_log

end StandardUpperBounds

section DeficiencyComparison

/-- Truncating-difference upper bound for prefix-free Kolmogorov complexity on `ℕ` (with truncating
natural-number subtraction `n - d`, equal to `0` when `n ≤ d`): there exists `c : ℕ` such that
$K(n \mathbin{\dot{-}} d) \le K(n) + 2\,|\mathrm{bits}(d)| + c$ for all `n d : ℕ`. -/
theorem prefixComplexityNat_sub_le :
    ∃ c : ℕ, ∀ n d : ℕ,
      prefixComplexityNat (n - d) ≤ prefixComplexityNat n + 2 * d.bits.length + c := by
  obtain ⟨cS, hcS⟩ := exists_evalPrefixCode_eq isPrefixFreeMachine_selfDelimMachine
  have hf : Primrec (fun xz : List Bool × List Bool ↦
      natAsString (xz.1.length - ofBits xz.2)) :=
    primrec_natAsString.comp (Primrec.nat_sub.comp
      (Primrec.list_length.comp Primrec.fst) (primrec_ofBits.comp Primrec.snd))
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_seqPrefixMachine univPrefixCode cS hf)
  refine ⟨c + 1, fun n d ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := exists_prog_prefixComplexity (natAsString n)
  rw [← evalPrefixCode_univPrefixCode] at hq
  have hs : d.bits ∈ evalPrefixCode cS (selfDelim d.bits) [] := by
    rw [hcS, selfDelimMachine_selfDelim]
    exact Part.mem_some d.bits
  have hmem := mem_seqPrefixMachine_of_mem (f := fun xz : List Bool × List Bool ↦
    natAsString (xz.1.length - ofBits xz.2)) hq hs
  simp only [length_natAsString, ofBits_bits] at hmem
  have hle := hc (q ++ selfDelim d.bits) (natAsString (n - d)) hmem
  rw [List.length_append, hqlen, length_selfDelim, ← prefixComplexityNat_def,
    ← prefixComplexityNat_def] at hle
  omega

/-- Natural-number randomness-deficiency comparison between plain and prefix-free Kolmogorov
complexity (with truncating natural-number subtraction `x.length - plainComplexity x`, equal to `0`
when `x.length ≤ plainComplexity x`): there exists `c : ℕ` such that
$(|x| \mathbin{\dot{-}} C(x)) + 2 K(x) \le 2|x| + 2 K(|x|) + c$ for every binary word `x`. -/
theorem length_sub_plainComplexity_add_two_mul_prefixComplexity_le :
    ∃ c : ℕ, ∀ x : List Bool,
      x.length - plainComplexity x + 2 * prefixComplexity x ≤
        2 * x.length + 2 * prefixComplexityNat x.length + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_length_add_prefixComplexityNat
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_plainComplexity_add_prefixComplexityNat
  obtain ⟨c₃, hc₃⟩ := prefixComplexityNat_sub_le
  refine ⟨max (2 * c₁) (2 * c₂ + 2 * c₃ + 8), fun x ↦ ?_⟩
  by_cases hle : plainComplexity x ≤ x.length
  · have hsub : x.length - (x.length - plainComplexity x) = plainComplexity x := by omega
    have hK : prefixComplexityNat (plainComplexity x) ≤
        prefixComplexityNat x.length + 2 * (x.length - plainComplexity x).bits.length + c₃ := by
      simpa [hsub] using hc₃ x.length (x.length - plainComplexity x)
    have hbits := four_mul_length_bits_le (x.length - plainComplexity x)
    have h₂ := hc₂ x
    omega
  · have h₁ := hc₁ x
    omega

/-- Real-valued randomness-deficiency comparison between plain and prefix-free Kolmogorov complexity
(with genuine subtraction in `ℝ`): there exists a constant `c : ℝ` such that
$|x| - C(x) \le 2(|x| + K(|x|) - K(x)) + c$ for every binary word `x`. -/
theorem length_sub_plainComplexity_le_two_mul :
    ∃ c : ℝ, ∀ x : List Bool,
      (x.length : ℝ) - (plainComplexity x : ℝ) ≤
        2 * ((x.length : ℝ) + (prefixComplexityNat x.length : ℝ) - (prefixComplexity x : ℝ)) +
          c := by
  obtain ⟨c, hc⟩ := length_sub_plainComplexity_add_two_mul_prefixComplexity_le
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_length_add_prefixComplexityNat
  refine ⟨(c : ℝ) + 2 * (c₁ : ℝ), fun x ↦ ?_⟩
  by_cases hle : plainComplexity x ≤ x.length
  · have hcast : ((x.length - plainComplexity x + 2 * prefixComplexity x : ℕ) : ℝ) ≤
        ((2 * x.length + 2 * prefixComplexityNat x.length + c : ℕ) : ℝ) := by
      exact_mod_cast hc x
    push_cast [hle] at hcast
    linarith
  · have h₁ : ((prefixComplexity x : ℕ) : ℝ) ≤
        ((x.length + prefixComplexityNat x.length + c₁ : ℕ) : ℝ) := by
      exact_mod_cast hc₁ x
    have hlt : (x.length : ℝ) < (plainComplexity x : ℝ) := by
      exact_mod_cast not_le.mp hle
    push_cast at h₁
    linarith

/-- Asymptotic randomness-deficiency comparison in `ℝ`: the plain randomness deficiency
$|x| - C(x)$ is bounded above up to an additive real constant by twice the prefix-free randomness
deficiency $2(|x| + K(|x|) - K(x))$ ($|x| - C(x) \le^+ 2(|x| + K(|x|) - K(x))$). -/
theorem asymptoticLe_length_sub_plainComplexity :
    (fun x : List Bool ↦ (x.length : ℝ) - (plainComplexity x : ℝ)) ≤⁺
      (fun x : List Bool ↦
        2 * ((x.length : ℝ) + (prefixComplexityNat x.length : ℝ) - (prefixComplexity x : ℝ))) :=
  asymptoticLe_iff.mpr length_sub_plainComplexity_le_two_mul

end DeficiencyComparison

end Computability

end
