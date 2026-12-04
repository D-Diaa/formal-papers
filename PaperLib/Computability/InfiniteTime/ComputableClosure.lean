module

public import PaperLib.Computability.InfiniteTime.Composition
public import PaperLib.Computability.InfiniteTime.LimitComputable
public import PaperLib.Computability.InfiniteTime.Primrec
public import PaperLib.Computability.TMComputable.ComputableEval
public import PaperLib.Computability.TMComputable.Uncomputability

/-!
# Algebraic Closure, Monotone-Limit Busy Beaver Computability, and Pointclass Helpers for ITTMs

This module combines the sequential/pairing composition engine
(`PaperLib.Computability.InfiniteTime.Composition`), the classical `Computable`/`Primrec`
register-program compiler (`PaperLib.Computability.InfiniteTime.Primrec`), the monotone
$\omega$-limit evaluator (`PaperLib.Computability.InfiniteTime.LimitComputable`), and the
primitive-recursive Busy Beaver approximation
(`PaperLib.Computability.TMComputable.ComputableEval`) to establish:

1. **Unary and binary algebraic closure of `IsITTMComputableUnary`**: pre- and post-composition
   with classical `Computable`/`Primrec` functions, binary `Computable₂`/`Primrec₂` combination
   via Cantor pairing, constants, addition, truncated subtraction, multiplication, exponentiation,
   factorial, `max`, and `min`.
2. **Monotone $\omega$-limit computability from classical `Computable₂` approximations and Radó's
   Busy Beaver**: any attained supremum of a `Computable₂` (or `Primrec₂`) sequence is
   $3$-tape ITTM-computable on unary tapes, yielding unconditionally
   `IsITTMComputableUnary finitaryBusyBeaverSigma` and an explicit witness separating
   `IsITTMComputableUnary` from classical `IsUnaryTMComputable`.
3. **Semi-decidable pointclass closure helpers**: coordinate cylinders
   (`isITTMSemiDecidableRel_computable_snd`, `IsITTMSemiDecidableNat.fst_preimage`,
   `IsITTMSemiDecidableNat.snd_preimage`), vertical slicing (`IsITTMSemiDecidableRel.slice`),
   and pullbacks along classical computable maps (`IsITTMSemiDecidableNat.preimage_of_computable`,
   `IsITTMSemiDecidableRel.preimage_of_computable`).

## Main declarations

- `IsITTMComputableUnary.const`, `IsITTMComputableUnary.comp_computable`,
  `IsITTMComputableUnary.computable_comp`, `IsITTMComputableUnary.comp_primrec`,
  `IsITTMComputableUnary.primrec_comp`, `IsITTMComputableUnary.comp₂_computable`,
  `IsITTMComputableUnary.comp₂_primrec`: composition and binary closure of unary $3$-tape ITTM
  computability with classical computable and primitive recursive functions.
- `IsITTMComputableUnary.add`, `IsITTMComputableUnary.sub`, `IsITTMComputableUnary.mul`,
  `IsITTMComputableUnary.pow`, `IsITTMComputableUnary.add_const`,
  `IsITTMComputableUnary.const_mul`, `IsITTMComputableUnary.factorial`,
  `IsITTMComputableUnary.max`, `IsITTMComputableUnary.min`: arithmetic closure of
  `IsITTMComputableUnary`.
- `isITTMComputableUnary_of_computable₂_monotone_limit`,
  `isITTMComputableUnary_of_primrec₂_monotone_limit`: monotone $\omega$-limit computability for
  attained suprema of classical `Computable₂` / `Primrec₂` sequences.
- `isITTMComputableUnary_finitaryBusyBeaverSigma`,
  `isITTMComputableUnary_finitaryBusyBeaverSigma_three_mul_add_one`,
  `exists_isITTMComputableUnary_not_isUnaryTMComputable`: unconditional $3$-tape ITTM
  computability of Radó's classical Busy Beaver function $\Sigma$ and strict separation from
  classical unary Turing computability.
- `isITTMSemiDecidableRel_rePred_snd`, `isITTMSemiDecidableRel_computable_snd`,
  `IsITTMSemiDecidableRel.slice`, `IsITTMSemiDecidableNat.fst_preimage`,
  `IsITTMSemiDecidableNat.snd_preimage`, `IsITTMSemiDecidableNat.preimage_of_computable`,
  `IsITTMSemiDecidableRel.preimage_of_computable`: semi-decidable cylinder, slice, and
  computable-preimage closure helpers for $\Sigma$-pointclass instantiation.
-/

@[expose] public section

section AlgebraicClosure

private lemma primrec_factorial : Primrec Nat.factorial := by
  refine Primrec.nat_iff.mpr <|
    (Nat.Primrec.prec1 1 (Nat.Primrec.mul.comp
      ((Nat.Primrec.succ.comp Nat.Primrec.left).pair Nat.Primrec.right))).of_eq fun n ↦ ?_
  simp only [Nat.unpair_pair, Nat.unpaired]
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg ((k + 1) * ·) ih

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Every constant function `fun _ ↦ c` on `ℕ` is $3$-tape ITTM-computable on unary tapes. -/
theorem IsITTMComputableUnary.const (c : ℕ) : IsITTMComputableUnary (fun _ : ℕ ↦ c) :=
  isITTMComputableUnary_of_primrec (Primrec.const c)

/-- Pre-composition of an ITTM-computable unary function with a classical computable function. -/
theorem IsITTMComputableUnary.comp_computable {f g : ℕ → ℕ}
    (hg : IsITTMComputableUnary g) (hf : Computable f) :
    IsITTMComputableUnary (g ∘ f) :=
  hg.comp (isITTMComputableUnary_of_computable hf)

/-- Post-composition of an ITTM-computable unary function with a classical computable function. -/
theorem IsITTMComputableUnary.computable_comp {f g : ℕ → ℕ}
    (hg : Computable g) (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (g ∘ f) :=
  (isITTMComputableUnary_of_computable hg).comp hf

/-- Pre-composition of an ITTM-computable unary function with a primitive recursive function. -/
theorem IsITTMComputableUnary.comp_primrec {f g : ℕ → ℕ}
    (hg : IsITTMComputableUnary g) (hf : Primrec f) :
    IsITTMComputableUnary (g ∘ f) :=
  hg.comp_computable hf.to_comp

/-- Post-composition of an ITTM-computable unary function with a primitive recursive function. -/
theorem IsITTMComputableUnary.primrec_comp {f g : ℕ → ℕ}
    (hg : Primrec g) (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (g ∘ f) :=
  hf.computable_comp hg.to_comp

/-- Binary combination of two ITTM-computable unary functions via any classical binary computable
function `h : ℕ → ℕ → ℕ`. -/
theorem IsITTMComputableUnary.comp₂_computable {h : ℕ → ℕ → ℕ} (hh : Computable₂ h)
    {f g : ℕ → ℕ} (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ h (f n) (g n)) := by
  have hcode : IsITTMComputableUnary (fun p : ℕ ↦ h (Nat.unpair p).1 (Nat.unpair p).2) :=
    isITTMComputableUnary_of_computable (Computable.comp hh Computable.unpair)
  simpa only [Function.comp_def, Nat.unpair_pair] using hcode.comp (hf.natPair hg)

/-- Binary combination of two ITTM-computable unary functions via any binary primitive recursive
function `h : ℕ → ℕ → ℕ`. -/
theorem IsITTMComputableUnary.comp₂_primrec {h : ℕ → ℕ → ℕ} (hh : Primrec₂ h)
    {f g : ℕ → ℕ} (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ h (f n) (g n)) :=
  IsITTMComputableUnary.comp₂_computable hh.to_comp hf hg

/-- Closure of `IsITTMComputableUnary` under pointwise addition. -/
theorem IsITTMComputableUnary.add {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ f n + g n) :=
  IsITTMComputableUnary.comp₂_primrec Primrec.nat_add hf hg

/-- Closure of `IsITTMComputableUnary` under pointwise truncated subtraction on `ℕ`. -/
theorem IsITTMComputableUnary.sub {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ f n - g n) :=
  IsITTMComputableUnary.comp₂_primrec Primrec.nat_sub hf hg

/-- Closure of `IsITTMComputableUnary` under pointwise multiplication. -/
theorem IsITTMComputableUnary.mul {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ f n * g n) :=
  IsITTMComputableUnary.comp₂_primrec Primrec.nat_mul hf hg

/-- Closure of `IsITTMComputableUnary` under pointwise exponentiation `f n ^ g n`. -/
theorem IsITTMComputableUnary.pow {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ f n ^ g n) :=
  IsITTMComputableUnary.comp₂_primrec primrec₂_pow hf hg

/-- Closure of `IsITTMComputableUnary` under adding a constant `c : ℕ`. -/
theorem IsITTMComputableUnary.add_const {f : ℕ → ℕ} (hf : IsITTMComputableUnary f) (c : ℕ) :
    IsITTMComputableUnary (fun n ↦ f n + c) :=
  hf.add (.const c)

/-- Closure of `IsITTMComputableUnary` under left multiplication by a constant `c : ℕ`. -/
theorem IsITTMComputableUnary.const_mul (c : ℕ) {f : ℕ → ℕ} (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (fun n ↦ c * f n) :=
  (IsITTMComputableUnary.const c).mul hf

/-- Closure of `IsITTMComputableUnary` under factorial `fun n ↦ (f n).factorial`. -/
theorem IsITTMComputableUnary.factorial {f : ℕ → ℕ} (hf : IsITTMComputableUnary f) :
    IsITTMComputableUnary (fun n ↦ (f n).factorial) :=
  hf.primrec_comp primrec_factorial

/-- Closure of `IsITTMComputableUnary` under pointwise `max`. -/
theorem IsITTMComputableUnary.max {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ Max.max (f n) (g n)) := by
  have heq : (fun n ↦ f n + (g n - f n)) = (fun n ↦ Max.max (f n) (g n)) := by
    funext n; omega
  rw [← heq]
  exact hf.add (hg.sub hf)

/-- Closure of `IsITTMComputableUnary` under pointwise `min`. -/
theorem IsITTMComputableUnary.min {f g : ℕ → ℕ}
    (hf : IsITTMComputableUnary f) (hg : IsITTMComputableUnary g) :
    IsITTMComputableUnary (fun n ↦ Min.min (f n) (g n)) := by
  have heq : (fun n ↦ f n - (f n - g n)) = (fun n ↦ Min.min (f n) (g n)) := by
    funext n; omega
  rw [← heq]
  exact hf.sub (hf.sub hg)

end AlgebraicClosure

section MonotoneLimitAndBusyBeaver

/-- Any total function `G : ℕ → ℕ` that is the attained supremum (`∀ x t, g x t ≤ G x` and
`∀ x, ∃ t₀, G x ≤ g x t₀`) of a classical binary computable function `g : ℕ → ℕ → ℕ` is $3$-tape
ITTM-computable on unary tapes (`IsITTMComputableUnary G`). -/
theorem isITTMComputableUnary_of_computable₂_monotone_limit {g : ℕ → ℕ → ℕ} {G : ℕ → ℕ}
    (hg : Computable₂ g) (hle : ∀ x t : ℕ, g x t ≤ G x)
    (hge : ∀ x : ℕ, ∃ t₀ : ℕ, G x ≤ g x t₀) :
    IsITTMComputableUnary G := by
  obtain ⟨K, p, outReg, hp⟩ := exists_regProg_two_of_computable₂ hg
  exact isITTMComputableUnary_of_regProg_monotone_limit p outReg hp hle hge

/-- Primitive-recursive specialization of `isITTMComputableUnary_of_computable₂_monotone_limit`. -/
theorem isITTMComputableUnary_of_primrec₂_monotone_limit {g : ℕ → ℕ → ℕ} {G : ℕ → ℕ}
    (hg : Primrec₂ g) (hle : ∀ x t : ℕ, g x t ≤ G x)
    (hge : ∀ x : ℕ, ∃ t₀ : ℕ, G x ≤ g x t₀) :
    IsITTMComputableUnary G :=
  isITTMComputableUnary_of_computable₂_monotone_limit hg.to_comp hle hge

/-- **Unconditional ITTM-computability of Radó's Busy Beaver function $\Sigma$**:
`finitaryBusyBeaverSigma` is $3$-tape ITTM-computable on unary tapes, obtained as the monotone
$\omega$-limit of its primitive recursive step-bounded approximation
`finitaryBusyBeaverApprox`. -/
theorem isITTMComputableUnary_finitaryBusyBeaverSigma :
    IsITTMComputableUnary finitaryBusyBeaverSigma :=
  isITTMComputableUnary_of_primrec₂_monotone_limit primrec_finitaryBusyBeaverApprox
    finitaryBusyBeaverApprox_le_sigma fun n ↦
      let ⟨T, hT⟩ := exists_t_finitaryBusyBeaverApprox_eq_sigma n
      ⟨T, (hT T le_rfl).ge⟩

/-- The Busy Beaver growth function `n ↦ finitaryBusyBeaverSigma (3 * n) + 1` is $3$-tape
ITTM-computable on unary tapes. -/
theorem isITTMComputableUnary_finitaryBusyBeaverSigma_three_mul_add_one :
    IsITTMComputableUnary (fun n : ℕ ↦ finitaryBusyBeaverSigma (3 * n) + 1) :=
  (isITTMComputableUnary_finitaryBusyBeaverSigma.comp_primrec
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).add_const 1

/-- **Strict separation of ITTMs from classical Turing machines**: there exists a total function
`f : ℕ → ℕ` (explicitly `n ↦ finitaryBusyBeaverSigma (3 * n) + 1`) that is $3$-tape
ITTM-computable on unary tapes but not classically unary TM-computable. -/
theorem exists_isITTMComputableUnary_not_isUnaryTMComputable :
    ∃ f : ℕ → ℕ, IsITTMComputableUnary f ∧ ¬ IsUnaryTMComputable f :=
  ⟨fun n ↦ finitaryBusyBeaverSigma (3 * n) + 1,
    isITTMComputableUnary_finitaryBusyBeaverSigma_three_mul_add_one,
    not_isUnaryTMComputable_finitaryBusyBeaverSigma_three_mul_add_one⟩

end MonotoneLimitAndBusyBeaver

section SemiDecidablePointclassClosure

/-- For any recursively enumerable set `E : Set ℕ`, the second-coordinate cylinder
`{p : ℕ × ℕ | p.2 ∈ E}` is ITTM-semi-decidable as a binary relation. -/
theorem isITTMSemiDecidableRel_rePred_snd (E : Set ℕ) (hE : REPred (· ∈ E)) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | p.2 ∈ E} :=
  isITTMSemiDecidableRel_of_rePred (Partrec.comp hE Computable.snd)

/-- For any computable set `E : Set ℕ`, the second-coordinate cylinder
`{p : ℕ × ℕ | p.2 ∈ E}` is ITTM-semi-decidable as a binary relation. -/
theorem isITTMSemiDecidableRel_computable_snd (E : Set ℕ) (hE : ComputablePred (· ∈ E)) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | p.2 ∈ E} :=
  isITTMSemiDecidableRel_rePred_snd E hE.to_re

/-- Every vertical slice `{x : ℕ | (x, k) ∈ R}` of an ITTM-semi-decidable binary relation `R`
is an ITTM-semi-decidable subset of `ℕ`. -/
theorem IsITTMSemiDecidableRel.slice {R : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R) (k : ℕ) :
    IsITTMSemiDecidableNat {x : ℕ | (x, k) ∈ R} :=
  hR.preimage_of_computableUnary .id (.const k)

/-- The first-coordinate cylinder `{p : ℕ × ℕ | p.1 ∈ A}` of an ITTM-semi-decidable subset
`A : Set ℕ` is an ITTM-semi-decidable binary relation. -/
theorem IsITTMSemiDecidableNat.fst_preimage {A : Set ℕ} (hA : IsITTMSemiDecidableNat A) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | p.1 ∈ A} := by
  rw [isITTMSemiDecidableRel_iff]
  exact hA.preimage_of_computableUnary
    (isITTMComputableUnary_of_primrec (Primrec.fst.comp Primrec.unpair))

/-- The second-coordinate cylinder `{p : ℕ × ℕ | p.2 ∈ A}` of an ITTM-semi-decidable subset
`A : Set ℕ` is an ITTM-semi-decidable binary relation. -/
theorem IsITTMSemiDecidableNat.snd_preimage {A : Set ℕ} (hA : IsITTMSemiDecidableNat A) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | p.2 ∈ A} := by
  rw [isITTMSemiDecidableRel_iff]
  exact hA.preimage_of_computableUnary
    (isITTMComputableUnary_of_primrec (Primrec.snd.comp Primrec.unpair))

/-- Pulling back an ITTM-semi-decidable subset `A : Set ℕ` along any classical computable function
`f : ℕ → ℕ` yields an ITTM-semi-decidable subset `f ⁻¹' A`. -/
theorem IsITTMSemiDecidableNat.preimage_of_computable {A : Set ℕ} {f : ℕ → ℕ}
    (hA : IsITTMSemiDecidableNat A) (hf : Computable f) :
    IsITTMSemiDecidableNat (f ⁻¹' A) :=
  hA.preimage_of_computableUnary (isITTMComputableUnary_of_computable hf)

/-- Pulling back an ITTM-semi-decidable binary relation `R : Set (ℕ × ℕ)` along any classical
computable map `φ : ℕ × ℕ → ℕ × ℕ` yields an ITTM-semi-decidable binary relation `φ ⁻¹' R`. -/
theorem IsITTMSemiDecidableRel.preimage_of_computable {R : Set (ℕ × ℕ)} {φ : ℕ × ℕ → ℕ × ℕ}
    (hR : IsITTMSemiDecidableRel R) (hφ : Computable φ) :
    IsITTMSemiDecidableRel (φ ⁻¹' R) :=
  hR.preimage_of_computableCode
    (isITTMComputableUnary_of_computable
      (Computable.comp Primrec₂.natPair.to_comp (hφ.comp Computable.unpair)))

end SemiDecidablePointclassClosure

end
