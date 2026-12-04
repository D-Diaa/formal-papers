module

public import PaperLib.ModelTheory.GuardedFragment.Defs
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Binary Polish Bit-Chunk Encodings for GF and LFD Formulas

Canonical injective binary encodings (`List Bool`) for formulas of the Logic of Functional
Dependence (`FirstOrder.Language.LFDFormula`) and the equality-free Guarded Fragment
(`FirstOrder.Language.GFFormula`) over the canonical countable purely relational signature
`PaperLib.ModelTheory.GuardedFragment.GFArityLang`, built over `Computability.encodeBitChunks`
and `Computability.encodeBinaryNat`, together with arbitrarily padded encodings and polynomial-time
padding transformations under standard Lean axioms.

## Main declarations

- `PaperLib.ModelTheory.GuardedFragment.GFArityLang`: canonical countable purely relational
  signature with empty function symbols and `ℕ`-indexed relation symbols at every arity.
- `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeTokens`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeFixed`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeUnbounded`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeTokens_prefix_inj`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeFixed_injective`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.encodeUnbounded_injective`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.length_encodeTokens`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.le_length_encodeUnbounded`,
  `PaperLib.ModelTheory.GuardedFragment.LFDFormula.size_le_length_encodeFixed`: Polish bit-chunk
  encodings, prefix uniqueness, injectivity, and length bounds for `LFDFormula`.
- `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeTokens`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeFixed`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeUnbounded`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeUnboundedWithPad`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodePadded`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeTokens_prefix_inj`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeFixed_injective`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodeUnbounded_injective`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.encodePadded_injective`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.length_encodeUnbounded_add_le_encodePadded`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.pad_le_length_encodePadded`,
  `PaperLib.ModelTheory.GuardedFragment.GFFormula.le_length_encodeUnbounded`: Polish bit-chunk
  encodings, prefix uniqueness, injectivity, and padding length bounds for `GFFormula`.
- `PaperLib.ModelTheory.GuardedFragment.computableInPolyTime_encodeGFFixed_to_encodePadded`,
  `PaperLib.ModelTheory.GuardedFragment.computableInPolyTime_gfPadded_of_unbounded_with_pad`:
  polynomial-time padding transformations.

## References

- E. Grädel (1999), "On the Restraining Power of Guards", *Journal of Symbolic Logic* **64**(4),
  1719–1742.
- E. Grädel, P. G. Kolaitis, L. Libkin, M. Marx, J. Spencer, M. Y. Vardi, Y. Venema, and
  S. Weinstein (2007), *Finite Model Theory and Its Applications*, Springer.
- M. Marx and Y. Venema (2007), "Local Variations on a Loose Theme: Modal Logic and Decidability",
  in *Finite Model Theory and Its Applications*, Springer, 371–429.
-/

namespace PaperLib.ModelTheory.GuardedFragment

open Computability FirstOrder FirstOrder.Language

/-! ### Section 1: Canonical Countable Relational Signature -/

/-- Canonical countable purely relational first-order signature with empty function symbols and
`ℕ`-indexed relation symbols at every arity. -/
public abbrev GFArityLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations _ := ℕ

section EncodingHelpers

private lemma finset_mask_inj {k : ℕ} {X₁ X₂ : Finset (Fin k)}
    (h : (List.finRange k).map (fun v ↦ decide (v ∈ X₁)) =
      (List.finRange k).map (fun v ↦ decide (v ∈ X₂))) : X₁ = X₂ := by
  ext v
  have hv := congrArg (fun l ↦ l[v.1]?) h
  have hlen : v.1 < (List.finRange k).length := by simp
  simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_finRange,
    Option.map_some, Option.some.injEq, decide_eq_decide] at hv
  simpa using hv

private lemma fin_tuple_encode_inj {k n : ℕ} {ts₁ ts₂ : Fin n → Fin k}
    (h : (List.finRange n).map (fun i ↦ encodeBinaryNat (ts₁ i).1) =
      (List.finRange n).map (fun i ↦ encodeBinaryNat (ts₂ i).1)) : ts₁ = ts₂ := by
  funext i
  have hi := congrArg (fun l ↦ l[i.1]?) h
  have hlen : i.1 < (List.finRange n).length := by simp
  simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_finRange,
    Option.map_some, Option.some.injEq] at hi
  exact Fin.ext (encodeBinaryNat_injective (by simpa using hi))

private lemma rel_payload_inj {k : ℕ} {n₁ n₂ r₁ r₂ : ℕ}
    {ts₁ : Fin n₁ → Fin k} {ts₂ : Fin n₂ → Fin k}
    (h : encodeBitChunks (encodeBinaryNat n₁ :: encodeBinaryNat r₁ ::
        (List.finRange n₁).map (fun i ↦ encodeBinaryNat (ts₁ i).1)) =
      encodeBitChunks (encodeBinaryNat n₂ :: encodeBinaryNat r₂ ::
        (List.finRange n₂).map (fun i ↦ encodeBinaryNat (ts₂ i).1))) :
    ∃ _ : n₁ = n₂, r₁ = r₂ ∧ HEq ts₁ ts₂ := by
  have hc := encodeBitChunks_injective h
  simp only [List.cons.injEq] at hc
  obtain ⟨hn_enc, hr_enc, hts⟩ := hc
  have hn : n₁ = n₂ := encodeBinaryNat_injective hn_enc
  have hr : r₁ = r₂ := encodeBinaryNat_injective hr_enc
  refine ⟨hn, hr, ?_⟩
  subst hn
  exact heq_of_eq (fin_tuple_encode_inj hts)

private lemma sigma_replicate_inj {F : ℕ → Type*} {enc : ∀ k, F k → List (List Bool)}
    (henc : ∀ k, Function.Injective (enc k)) {k₁ k₂ : ℕ} {φ₁ : F k₁} {φ₂ : F k₂}
    (h : encodeBitChunks (List.replicate k₁ true :: enc k₁ φ₁) =
      encodeBitChunks (List.replicate k₂ true :: enc k₂ φ₂)) :
    (⟨k₁, φ₁⟩ : Σ k, F k) = ⟨k₂, φ₂⟩ := by
  have hc := encodeBitChunks_injective h
  simp only [List.cons.injEq] at hc
  have hk : k₁ = k₂ := by simpa using congrArg List.length hc.1
  subst hk; obtain rfl := henc _ hc.2; rfl

end EncodingHelpers

/-! ### Section 2: Polish Bit-Chunk Encodings for `LFDFormula` -/

namespace LFDFormula

/-- Pre-order Polish bit-chunk sequence representing an `LFDFormula GFArityLang (Fin k)`. -/
@[expose] public def encodeTokens {k : ℕ} :
    FirstOrder.Language.LFDFormula GFArityLang (Fin k) → List (List Bool)
  | .top => [ [false, false, false] ]
  | .rel (n := n) r ts =>
      [ [false, false, true] ++ encodeBitChunks ([encodeBinaryNat n, encodeBinaryNat r] ++
        (List.finRange n).map (fun i ↦ encodeBinaryNat (ts i).1)) ]
  | .dep X u =>
      [ [false, true, false] ++ encodeBitChunks
        [(List.finRange k).map (fun v ↦ decide (v ∈ X)), encodeBinaryNat u.1] ]
  | .not φ => [false, true, true] :: encodeTokens φ
  | .and φ ψ => [true, false, false] :: (encodeTokens φ ++ encodeTokens ψ)
  | .existsDep X φ =>
      ([true, false, true] ++ (List.finRange k).map (fun v ↦ decide (v ∈ X))) ::
        encodeTokens φ

@[simp, grind =]
public lemma encodeTokens_top {k : ℕ} :
    encodeTokens (.top : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) =
      [ [false, false, false] ] := by rfl

@[simp, grind =]
public lemma encodeTokens_rel {k n : ℕ} (r : ℕ) (ts : Fin n → Fin k) :
    encodeTokens (FirstOrder.Language.LFDFormula.rel (L := GFArityLang) r ts) =
      [ [false, false, true] ++ encodeBitChunks ([encodeBinaryNat n, encodeBinaryNat r] ++
        (List.finRange n).map (fun i ↦ encodeBinaryNat (ts i).1)) ] := by rfl

@[simp, grind =]
public lemma encodeTokens_dep {k : ℕ} (X : Finset (Fin k)) (u : Fin k) :
    encodeTokens (FirstOrder.Language.LFDFormula.dep (L := GFArityLang) X u) =
      [ [false, true, false] ++ encodeBitChunks
        [(List.finRange k).map (fun v ↦ decide (v ∈ X)), encodeBinaryNat u.1] ] := by rfl

@[simp, grind =]
public lemma encodeTokens_not {k : ℕ} (φ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    encodeTokens (.not φ) = [false, true, true] :: encodeTokens φ := by rfl

@[simp, grind =]
public lemma encodeTokens_and {k : ℕ}
    (φ ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    encodeTokens (.and φ ψ) =
      [true, false, false] :: (encodeTokens φ ++ encodeTokens ψ) := by rfl

@[simp, grind =]
public lemma encodeTokens_existsDep {k : ℕ} (X : Finset (Fin k))
    (φ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    encodeTokens (.existsDep X φ) =
      ([true, false, true] ++ (List.finRange k).map (fun v ↦ decide (v ∈ X))) ::
        encodeTokens φ := by rfl

/-- Fixed-arity binary bit encoding of `LFDFormula GFArityLang (Fin k)`. -/
@[expose] public def encodeFixed (k : ℕ)
    (ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) : List Bool :=
  encodeBitChunks (encodeTokens ψ)

public lemma encodeFixed_def (k : ℕ)
    (ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    encodeFixed k ψ = encodeBitChunks (encodeTokens ψ) := by rfl

/-- Unbounded-arity binary bit encoding of `Σ k, LFDFormula GFArityLang (Fin k)`, prepending the
unary variable-count chunk `List.replicate k true`. -/
@[expose] public def encodeUnbounded
    (p : Σ k : ℕ, FirstOrder.Language.LFDFormula GFArityLang (Fin k)) : List Bool :=
  encodeBitChunks (List.replicate p.1 true :: encodeTokens p.2)

public lemma encodeUnbounded_def
    (p : Σ k : ℕ, FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    encodeUnbounded p = encodeBitChunks (List.replicate p.1 true :: encodeTokens p.2) := by rfl

/-- Polish prefix uniqueness for `LFDFormula.encodeTokens`. -/
public theorem encodeTokens_prefix_inj {k : ℕ}
    {φ ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)}
    {r₁ r₂ : List (List Bool)} (h : encodeTokens φ ++ r₁ = encodeTokens ψ ++ r₂) :
    φ = ψ ∧ r₁ = r₂ := by
  induction φ generalizing ψ r₁ r₂ with
  | top =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, false_and, and_false,
      true_and, and_true] at h
    exact ⟨rfl, h⟩
  | rel r₁' ts₁ =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hn, hr, hts⟩ := rel_payload_inj hhead
    subst hn; subst hr; have hts_eq : ts₁ = _ := eq_of_heq hts; subst hts_eq
    exact ⟨rfl, htail⟩
  | dep X₁ u₁ =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and] at h
    obtain ⟨hhead, htail⟩ := h
    have hc := encodeBitChunks_injective hhead
    simp only [List.cons.injEq, and_true] at hc
    have hX : X₁ = _ := finset_mask_inj hc.1
    have hu : u₁ = _ := Fin.ext (encodeBinaryNat_injective hc.2)
    subst hX; subst hu; exact ⟨rfl, htail⟩
  | not φ₁ ih =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
    obtain ⟨hφ, hr⟩ := ih h; exact ⟨congrArg FirstOrder.Language.LFDFormula.not hφ, hr⟩
  | and φ₁ ψ₁ ihφ ihψ =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
    case and φ₂ ψ₂ =>
      have ht : encodeTokens φ₁ ++ (encodeTokens ψ₁ ++ r₁) =
          encodeTokens φ₂ ++ (encodeTokens ψ₂ ++ r₂) := by
        simpa only [List.append_assoc] using h
      obtain ⟨hφ, hmid⟩ := ihφ ht; obtain ⟨hψ, hr⟩ := ihψ hmid
      exact ⟨congrArg₂ FirstOrder.Language.LFDFormula.and hφ hψ, hr⟩
  | existsDep X₁ φ₁ ih =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_dep,
      encodeTokens_not, encodeTokens_and, encodeTokens_existsDep, List.cons_append,
      List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and] at h
    obtain ⟨hhead, htail⟩ := h
    have hX : X₁ = _ := finset_mask_inj hhead
    obtain ⟨hφ, hr⟩ := ih htail; subst hX; subst hφ; exact ⟨rfl, hr⟩

/-- Injectivity of `LFDFormula.encodeTokens`. -/
public theorem encodeTokens_injective {k : ℕ} :
    Function.Injective (encodeTokens (k := k)) := by
  intro φ ψ h
  exact (encodeTokens_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Injectivity of `LFDFormula.encodeFixed k`. -/
public theorem encodeFixed_injective (k : ℕ) : Function.Injective (encodeFixed k) := by
  intro φ ψ h
  exact encodeTokens_injective (encodeBitChunks_injective h)

/-- Injectivity of `LFDFormula.encodeUnbounded`. -/
public theorem encodeUnbounded_injective : Function.Injective encodeUnbounded := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  rw [encodeUnbounded_def, encodeUnbounded_def] at h
  dsimp only at h
  exact sigma_replicate_inj (F := fun k ↦ FirstOrder.Language.LFDFormula GFArityLang (Fin k))
    (fun _ ↦ encodeTokens_injective) h

/-- Exact chunk count of `LFDFormula.encodeTokens`: every AST node emits one chunk. -/
public theorem length_encodeTokens {k : ℕ}
    (ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    (encodeTokens ψ).length = ψ.size := by
  induction ψ with
  | top | rel _ _ | dep _ _ => simp
  | not _ ih | existsDep _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- The arity index `k` is bounded above by the encoded length of `encodeUnbounded ⟨k, ψ⟩`. -/
public theorem le_length_encodeUnbounded (k : ℕ)
    (ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    k ≤ (encodeUnbounded ⟨k, ψ⟩).length := by
  rw [encodeUnbounded_def, length_encodeBitChunks_cons, List.length_replicate]
  dsimp only
  omega

/-- The AST size `ψ.size` is bounded above by `(encodeFixed k ψ).length`. -/
public theorem size_le_length_encodeFixed (k : ℕ)
    (ψ : FirstOrder.Language.LFDFormula GFArityLang (Fin k)) :
    ψ.size ≤ (encodeFixed k ψ).length := by
  rw [encodeFixed_def, ← length_encodeTokens ψ]
  exact length_le_length_encodeBitChunks (encodeTokens ψ)

end LFDFormula

/-! ### Section 3: Polish Bit-Chunk Encodings for `GFFormula` -/

namespace GFFormula

/-- Pre-order Polish bit-chunk sequence representing a `GFFormula GFArityLang (Fin k)`. -/
@[expose] public def encodeTokens {k : ℕ} :
    FirstOrder.Language.GFFormula GFArityLang (Fin k) → List (List Bool)
  | .top => [ [false, false, false] ]
  | .rel (n := n) r ts =>
      [ [false, false, true] ++ encodeBitChunks ([encodeBinaryNat n, encodeBinaryNat r] ++
        (List.finRange n).map (fun i ↦ encodeBinaryNat (ts i).1)) ]
  | .not φ => [false, true, false] :: encodeTokens φ
  | .and φ ψ => [false, true, true] :: (encodeTokens φ ++ encodeTokens ψ)
  | .existsGuarded Y G φ =>
      ([true, false, false] ++ encodeBitChunks
        [(List.finRange k).map (fun v ↦ decide (v ∈ Y)), encodeBinaryNat G.n,
          encodeBinaryNat G.R,
          encodeBitChunks ((List.finRange G.n).map (fun i ↦ encodeBinaryNat (G.ts i).1))]) ::
        encodeTokens φ

@[simp, grind =]
public lemma encodeTokens_top {k : ℕ} :
    encodeTokens (.top : FirstOrder.Language.GFFormula GFArityLang (Fin k)) =
      [ [false, false, false] ] := by rfl

@[simp, grind =]
public lemma encodeTokens_rel {k n : ℕ} (r : ℕ) (ts : Fin n → Fin k) :
    encodeTokens (FirstOrder.Language.GFFormula.rel (L := GFArityLang) r ts) =
      [ [false, false, true] ++ encodeBitChunks ([encodeBinaryNat n, encodeBinaryNat r] ++
        (List.finRange n).map (fun i ↦ encodeBinaryNat (ts i).1)) ] := by rfl

@[simp, grind =]
public lemma encodeTokens_not {k : ℕ} (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodeTokens (.not φ) = [false, true, false] :: encodeTokens φ := by rfl

@[simp, grind =]
public lemma encodeTokens_and {k : ℕ}
    (φ ψ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodeTokens (.and φ ψ) =
      [false, true, true] :: (encodeTokens φ ++ encodeTokens ψ) := by rfl

@[simp, grind =]
public lemma encodeTokens_existsGuarded {k : ℕ} (Y : Finset (Fin k))
    (G : GFGuard GFArityLang (Fin k))
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodeTokens (.existsGuarded Y G φ) =
      ([true, false, false] ++ encodeBitChunks
        [(List.finRange k).map (fun v ↦ decide (v ∈ Y)), encodeBinaryNat G.n,
          encodeBinaryNat G.R,
          encodeBitChunks ((List.finRange G.n).map (fun i ↦ encodeBinaryNat (G.ts i).1))]) ::
        encodeTokens φ := by rfl

/-- Fixed-arity binary bit encoding of `GFFormula GFArityLang (Fin k)`. -/
@[expose] public def encodeFixed (k : ℕ)
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) : List Bool :=
  encodeBitChunks (encodeTokens φ)

public lemma encodeFixed_def (k : ℕ)
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodeFixed k φ = encodeBitChunks (encodeTokens φ) := by rfl

/-- Unbounded-arity binary bit encoding of `Σ k, GFFormula GFArityLang (Fin k)`, prepending the
unary variable-count chunk `List.replicate k true`. -/
@[expose] public def encodeUnbounded
    (p : Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) : List Bool :=
  encodeBitChunks (List.replicate p.1 true :: encodeTokens p.2)

public lemma encodeUnbounded_def
    (p : Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodeUnbounded p = encodeBitChunks (List.replicate p.1 true :: encodeTokens p.2) := by rfl

/-- Parameterized padded binary bit encoding inserting `m` `false`-bits between the unary arity
chunk and the Polish formula chunks. -/
@[expose] public def encodeUnboundedWithPad
    (p : (Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) × ℕ) : List Bool :=
  encodeBitChunks (List.replicate p.1.1 true :: List.replicate p.2 false :: encodeTokens p.1.2)

public lemma encodeUnboundedWithPad_def
    (p : (Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) × ℕ) :
    encodeUnboundedWithPad p = encodeBitChunks (List.replicate p.1.1 true ::
      List.replicate p.2 false :: encodeTokens p.1.2) := by rfl

/-- Arity-padded binary bit encoding of `Σ k, GFFormula GFArityLang (Fin k)` inserting a
padding chunk `List.replicate (pad k) false` after the variable-count chunk. -/
@[expose] public def encodePadded (pad : ℕ → ℕ)
    (p : Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) : List Bool :=
  encodeUnboundedWithPad (p, pad p.1)

public lemma encodePadded_def (pad : ℕ → ℕ)
    (p : Σ k : ℕ, FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    encodePadded pad p = encodeBitChunks (List.replicate p.1 true ::
      List.replicate (pad p.1) false :: encodeTokens p.2) := by rfl

private lemma gfGuard_payload_inj {k : ℕ} {Y₁ Y₂ : Finset (Fin k)}
    {G₁ G₂ : GFGuard GFArityLang (Fin k)}
    (h : encodeBitChunks [(List.finRange k).map (fun v ↦ decide (v ∈ Y₁)),
        encodeBinaryNat G₁.n, encodeBinaryNat G₁.R,
        encodeBitChunks ((List.finRange G₁.n).map (fun i ↦ encodeBinaryNat (G₁.ts i).1))] =
      encodeBitChunks [(List.finRange k).map (fun v ↦ decide (v ∈ Y₂)),
        encodeBinaryNat G₂.n, encodeBinaryNat G₂.R,
        encodeBitChunks ((List.finRange G₂.n).map (fun i ↦ encodeBinaryNat (G₂.ts i).1))]) :
    Y₁ = Y₂ ∧ G₁ = G₂ := by
  have hc := encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hc
  obtain ⟨hY_mask, hn_enc, hR_enc, hts_enc⟩ := hc
  have hY : Y₁ = Y₂ := finset_mask_inj hY_mask
  rcases G₁ with ⟨n₁, R₁, ts₁⟩
  rcases G₂ with ⟨n₂, R₂, ts₂⟩
  have hn : n₁ = n₂ := encodeBinaryNat_injective hn_enc
  have hR : R₁ = R₂ := encodeBinaryNat_injective hR_enc
  subst hn; subst hR
  have hts : ts₁ = ts₂ := fin_tuple_encode_inj (encodeBitChunks_injective hts_enc)
  subst hts
  exact ⟨hY, rfl⟩

/-- Polish prefix uniqueness for `GFFormula.encodeTokens`. -/
public theorem encodeTokens_prefix_inj {k : ℕ}
    {φ ψ : FirstOrder.Language.GFFormula GFArityLang (Fin k)}
    {r₁ r₂ : List (List Bool)} (h : encodeTokens φ ++ r₁ = encodeTokens ψ ++ r₂) :
    φ = ψ ∧ r₁ = r₂ := by
  induction φ generalizing ψ r₁ r₂ with
  | top =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_not,
      encodeTokens_and, encodeTokens_existsGuarded, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, false_and, and_false, true_and, and_true] at h
    exact ⟨rfl, h⟩
  | rel r₁' ts₁ =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_not,
      encodeTokens_and, encodeTokens_existsGuarded, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hn, hr, hts⟩ := rel_payload_inj hhead
    subst hn; subst hr; have hts_eq : ts₁ = _ := eq_of_heq hts; subst hts_eq
    exact ⟨rfl, htail⟩
  | not φ₁ ih =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_not,
      encodeTokens_and, encodeTokens_existsGuarded, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
    obtain ⟨hφ, hr⟩ := ih h; exact ⟨congrArg FirstOrder.Language.GFFormula.not hφ, hr⟩
  | and φ₁ ψ₁ ihφ ihψ =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_not,
      encodeTokens_and, encodeTokens_existsGuarded, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and, and_true] at h
    case and φ₂ ψ₂ =>
      have ht : encodeTokens φ₁ ++ (encodeTokens ψ₁ ++ r₁) =
          encodeTokens φ₂ ++ (encodeTokens ψ₂ ++ r₂) := by
        simpa only [List.append_assoc] using h
      obtain ⟨hφ, hmid⟩ := ihφ ht; obtain ⟨hψ, hr⟩ := ihψ hmid
      exact ⟨congrArg₂ FirstOrder.Language.GFFormula.and hφ hψ, hr⟩
  | existsGuarded Y₁ G₁ φ₁ ih =>
    cases ψ <;> simp only [encodeTokens_top, encodeTokens_rel, encodeTokens_not,
      encodeTokens_and, encodeTokens_existsGuarded, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, true_and] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hY, hG⟩ := gfGuard_payload_inj hhead
    obtain ⟨hφ, hr⟩ := ih htail; subst hY; subst hG; subst hφ; exact ⟨rfl, hr⟩

/-- Injectivity of `GFFormula.encodeTokens`. -/
public theorem encodeTokens_injective {k : ℕ} :
    Function.Injective (encodeTokens (k := k)) := by
  intro φ ψ h
  exact (encodeTokens_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Injectivity of `GFFormula.encodeFixed k`. -/
public theorem encodeFixed_injective (k : ℕ) : Function.Injective (encodeFixed k) := by
  intro φ ψ h
  exact encodeTokens_injective (encodeBitChunks_injective h)

/-- Injectivity of `GFFormula.encodeUnbounded`. -/
public theorem encodeUnbounded_injective : Function.Injective encodeUnbounded := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  rw [encodeUnbounded_def, encodeUnbounded_def] at h
  dsimp only at h
  exact sigma_replicate_inj (F := fun k ↦ FirstOrder.Language.GFFormula GFArityLang (Fin k))
    (fun _ ↦ encodeTokens_injective) h

/-- Injectivity of `GFFormula.encodePadded pad` for any padding function `pad : ℕ → ℕ`. -/
public theorem encodePadded_injective (pad : ℕ → ℕ) :
    Function.Injective (encodePadded pad) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  rw [encodePadded_def, encodePadded_def] at h
  dsimp only at h
  exact sigma_replicate_inj (F := fun k ↦ FirstOrder.Language.GFFormula GFArityLang (Fin k))
    (enc := fun k φ ↦ List.replicate (pad k) false :: encodeTokens φ)
    (fun _ _ _ heq ↦ encodeTokens_injective (List.cons.inj heq).2) h

/-- The padded encoding `encodePadded pad` adds at least `2 * pad k` bits over
`encodeUnbounded`. -/
public theorem length_encodeUnbounded_add_le_encodePadded (pad : ℕ → ℕ) (k : ℕ)
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    (encodeUnbounded ⟨k, φ⟩).length + 2 * pad k ≤ (encodePadded pad ⟨k, φ⟩).length := by
  rw [encodeUnbounded_def, encodePadded_def, length_encodeBitChunks_cons,
    length_encodeBitChunks_cons, length_encodeBitChunks_cons]
  simp only [List.length_replicate]
  omega

/-- The padding length `pad k` is bounded above by `(encodePadded pad ⟨k, φ⟩).length`. -/
public theorem pad_le_length_encodePadded (pad : ℕ → ℕ) (k : ℕ)
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    pad k ≤ (encodePadded pad ⟨k, φ⟩).length := by
  have h := length_encodeUnbounded_add_le_encodePadded pad k φ
  omega

/-- The arity index `k` is bounded above by `(encodeUnbounded ⟨k, φ⟩).length`. -/
public theorem le_length_encodeUnbounded (k : ℕ)
    (φ : FirstOrder.Language.GFFormula GFArityLang (Fin k)) :
    k ≤ (encodeUnbounded ⟨k, φ⟩).length := by
  rw [encodeUnbounded_def, length_encodeBitChunks_cons, List.length_replicate]
  dsimp only
  omega

end GFFormula

/-! ### Section 4: Polynomial-Time Padding Transformations -/

section PolyTimeHelpers

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma reencode_both {α β γ δ αΓ βΓ : Type}
    {ea₁ : α → List αΓ} {eb₁ : β → List βΓ} {ea₂ : γ → List αΓ} {eb₂ : δ → List βΓ}
    {g : α → β} {f : γ → δ} {k : γ → α} (hg : ComputableInPolyTime ea₁ eb₁ g)
    (ha : ∀ c, ea₂ c = ea₁ (k c)) (hb : ∀ c, eb₂ (f c) = eb₁ (g (k c))) :
    ComputableInPolyTime ea₂ eb₂ f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with
        outputsFun := fun c ↦ by
          simpa only [ha c, hb c] using M.outputsFun (k c) }⟩

end PolyTimeHelpers

/-- Prepending the constant arity chunk and padding chunk `List.replicate (pad k) false` maps
`GFFormula.encodeFixed k` to `GFFormula.encodePadded pad` in polynomial time. -/
public theorem computableInPolyTime_encodeGFFixed_to_encodePadded (pad : ℕ → ℕ) (k : ℕ) :
    ComputableInPolyTime (GFFormula.encodeFixed k) (GFFormula.encodePadded pad)
      (fun φ ↦ ⟨k, φ⟩) := by
  let c₁ : List Bool := List.replicate k true
  let c₂ : List Bool := List.replicate (pad k) false
  have h₁ : ComputableInPolyTime encodeBitChunks encodeBitChunks (fun xss ↦ c₂ :: xss) :=
    ((pconst c₂).prodMk (computableInPolyTime_id encodeBitChunks)).comp
      computableInPolyTime_bitChunks_cons
  have h₂ : ComputableInPolyTime encodeBitChunks encodeBitChunks (fun xss ↦ c₁ :: c₂ :: xss) :=
    ((pconst c₁).prodMk h₁).comp computableInPolyTime_bitChunks_cons
  exact reencode_both h₂ (fun φ ↦ GFFormula.encodeFixed_def k φ)
    (fun φ ↦ GFFormula.encodePadded_def pad ⟨k, φ⟩)

/-- Given a pair `(p, m)` in `GFFormula.encodeUnbounded × unaryUnit`, producing the padded binary
encoding `GFFormula.encodeUnboundedWithPad (p, m)` is computable in polynomial time. -/
public theorem computableInPolyTime_gfPadded_of_unbounded_with_pad :
    ComputableInPolyTime (encodeProdList GFFormula.encodeUnbounded unaryUnit)
      (id : List Bool → List Bool) GFFormula.encodeUnboundedWithPad := by
  have henc : ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool) encodeBitChunks :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hraw := computableInPolyTime_bitChunks_insert_replicate_false.comp henc
  refine reencode_both hraw
    (k := fun q ↦ (List.replicate q.1.1 true :: GFFormula.encodeTokens q.1.2, q.2)) ?_ ?_
  · rintro ⟨⟨k, φ⟩, m⟩; simp [encodeProdList_def, GFFormula.encodeUnbounded_def]
  · rintro ⟨⟨k, φ⟩, m⟩; simp [GFFormula.encodeUnboundedWithPad_def]

end PaperLib.ModelTheory.GuardedFragment
