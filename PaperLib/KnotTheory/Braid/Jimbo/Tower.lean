module

public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Tower Strand Embeddings, Connected-Sum Factorization, and $\mathfrak{sl}_N$ Link Evaluations

This module establishes block tensor-product intertwining for `TauCeti.BraidGroup.castAdd` and
`TauCeti.BraidGroup.natAdd` in the Jimbo representation `TauCeti.KnotTheory.jimbo`, proves
division-free disjoint-union and connected-sum factorization of weighted, writhe-normalized, and
reduced $\mathfrak{sl}_N$ traces, derives the universal closed-form $\mathfrak{sl}_N$ trace formula
for two-strand torus braids $\beta_2(m)$ ($m \in \mathbb{Z}$), and computes explicit
$\mathfrak{sl}_N$ invariants on the Hopf links, trefoils, granny and square knots, and the
figure-eight knot, proved under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.wordAppendBottom`: bottom-block word concatenation
  `Fin (n + 1) → ι` with `Fin m → ι`.

## Main results

- **Bottom-block word API**: `PaperLib.KnotTheory.wordAppendBottom_def`,
  `PaperLib.KnotTheory.wordAppendBottom_castLE`, `PaperLib.KnotTheory.wordAppendBottom_natAdd`,
  `PaperLib.KnotTheory.wordAppendBottom_inj`,
  `PaperLib.KnotTheory.wordAppendBottom_left_injective`,
  `PaperLib.KnotTheory.wordAppendBottom_right_injective`.
- **Bottom-block and top-block intertwining**:
  `PaperLib.KnotTheory.jimbo_castAdd_lmapDomain_wordAppendBottom`,
  `PaperLib.KnotTheory.jimbo_castAdd_single_wordAppendBottom`,
  `PaperLib.KnotTheory.jimbo_castAdd_single_wordAppendBottom_apply`,
  `PaperLib.KnotTheory.jimbo_castAdd_strandIncl_lmapDomain_append`,
  `PaperLib.KnotTheory.jimbo_castAdd_strandIncl_single_append`,
  `PaperLib.KnotTheory.jimbo_castAdd_strandIncl_single_append_apply`,
  `PaperLib.KnotTheory.jimbo_natAdd_lmapDomain_append`,
  `PaperLib.KnotTheory.jimbo_natAdd_single_append`,
  `PaperLib.KnotTheory.jimbo_natAdd_single_append_apply`.
- **Disjoint-union and connected-sum factorization**:
  `PaperLib.KnotTheory.jimboWeightedTrace_castAdd_strandIncl_mul_natAdd`,
  `PaperLib.KnotTheory.sum_jimboWeight_mul_jimboWeightedTrace_castAdd_mul_natAdd`,
  `PaperLib.MarkovBraid.jimboTrace_disjointUnion`,
  `PaperLib.MarkovBraid.sum_jimboWeight_mul_jimboTrace_connectedSum`,
  `PaperLib.MarkovBraid.jimboReducedTrace_connectedSum`,
  `PaperLib.MarkovBraid.jimboReducedTrace_disjointUnion`.
- **Two-strand torus recurrences and closed forms**:
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_zero`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_one`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_neg_one`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_skein`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_add_two`,
  `PaperLib.MarkovBraid.add_inv_mul_jimboTrace_twoStrand`,
  `PaperLib.MarkovBraid.add_inv_mul_jimboReducedTrace_twoStrand`.
- **Hopf links, trefoils, granny/square knots, and figure-eight knot**:
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_two`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_neg_two`,
  `PaperLib.MarkovBraid.jimboReducedTrace_twoStrand_two`,
  `PaperLib.MarkovBraid.jimboReducedTrace_twoStrand_neg_two`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_two_one_color`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_neg_two_one_color`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_zero_one_color`,
  `PaperLib.MarkovBraid.jimboTrace_hopf_pairwise_ne`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_three`,
  `PaperLib.MarkovBraid.jimboTrace_twoStrand_neg_three`,
  `PaperLib.MarkovBraid.jimboReducedTrace_twoStrand_three`,
  `PaperLib.MarkovBraid.jimboReducedTrace_twoStrand_neg_three`,
  `PaperLib.MarkovBraid.jimboReducedTrace_grannyKnot`,
  `PaperLib.MarkovBraid.jimboReducedTrace_squareKnot`,
  `PaperLib.MarkovBraid.jimboTrace_figureEightBraid`,
  `PaperLib.MarkovBraid.jimboTrace_figureEightBraid_expanded`,
  `PaperLib.MarkovBraid.jimboReducedTrace_figureEightBraid`.

## References

- M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*,
  Letters in Mathematical Physics (1986), doi:10.1007/bf00400222.
- V. F. R. Jones, *Hecke Algebra Representations of Braid Groups and Link Polynomials*,
  Annals of Mathematics (1987), doi:10.2307/1971403.
- W. B. R. Lickorish and K. C. Millett, *A polynomial invariant of oriented links*,
  Topology (1987), doi:10.1016/0040-9383(87)90025-5.
- V. G. Turaev, *The Yang-Baxter equation and invariants of links*,
  Inventiones mathematicae (1988), doi:10.1007/bf01393746.
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-0-387-68548-9.
-/

public section

open Function Finsupp
open scoped BigOperators

namespace PaperLib.KnotTheory

open TauCeti TauCeti.KnotTheory

section WordAppendBottom
variable {ι : Type*} {n m : ℕ}

/-- Concatenation $w_1 \mathbin{\Vert} w_2 : \mathrm{Fin}(n + m + 1) \to \iota$ of a bottom word
$w_1 : \mathrm{Fin}(n + 1) \to \iota$ with a top word $w_2 : \mathrm{Fin}\,m \to \iota$. -/
def wordAppendBottom (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι) : Fin (n + m + 1) → ι :=
  Fin.append w₁ w₂ ∘ Fin.cast (Nat.add_right_comm n 1 m).symm

/-- Defining equation for `PaperLib.KnotTheory.wordAppendBottom`. -/
theorem wordAppendBottom_def (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι) :
    wordAppendBottom w₁ w₂ = Fin.append w₁ w₂ ∘ Fin.cast (Nat.add_right_comm n 1 m).symm := (rfl)

/-- Evaluating `wordAppendBottom w₁ w₂` on the bottom `n + 1` indices recovers `w₁`. -/
@[simp, grind =]
theorem wordAppendBottom_castLE (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι) (i : Fin (n + 1)) :
    wordAppendBottom w₁ w₂ (Fin.castLE (by omega) i) = w₁ i := by
  rw [wordAppendBottom_def, Function.comp_apply,
    show Fin.cast (Nat.add_right_comm n 1 m).symm (Fin.castLE (by omega) i) = Fin.castAdd m i from
      Fin.ext (by simp), Fin.append_left]

/-- Evaluating `wordAppendBottom w₁ w₂` on the top `m` indices recovers `w₂`. -/
@[simp, grind =]
theorem wordAppendBottom_natAdd (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι) (j : Fin m) :
    wordAppendBottom w₁ w₂ (Fin.cast (Nat.add_right_comm n 1 m) (Fin.natAdd (n + 1) j)) = w₂ j := by
  rw [wordAppendBottom_def, Function.comp_apply,
    show Fin.cast (Nat.add_right_comm n 1 m).symm
        (Fin.cast (Nat.add_right_comm n 1 m) (Fin.natAdd (n + 1) j)) = Fin.natAdd (n + 1) j from
      Fin.ext (by simp), Fin.append_right]

/-- Two `wordAppendBottom` concatenations agree if and only if both components coincide. -/
@[simp, grind =]
theorem wordAppendBottom_inj {w₁ u₁ : Fin (n + 1) → ι} {w₂ u₂ : Fin m → ι} :
    wordAppendBottom w₁ w₂ = wordAppendBottom u₁ u₂ ↔ w₁ = u₁ ∧ w₂ = u₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · simpa only [wordAppendBottom_castLE] using congrFun h (Fin.castLE (by omega) i)
  · simpa only [wordAppendBottom_natAdd] using
      congrFun h (Fin.cast (Nat.add_right_comm n 1 m) (Fin.natAdd (n + 1) j))

/-- Appending a fixed suffix word $w_2 : \mathrm{Fin}\,m \to \iota$ is injective in $w_1$. -/
theorem wordAppendBottom_left_injective (w₂ : Fin m → ι) :
    Function.Injective (fun w₁ : Fin (n + 1) → ι ↦ wordAppendBottom w₁ w₂) :=
  fun _ _ h ↦ (wordAppendBottom_inj.mp h).1

/-- Appending to a fixed prefix word $w_1 : \mathrm{Fin}(n + 1) \to \iota$ is injective in $w_2$. -/
theorem wordAppendBottom_right_injective (w₁ : Fin (n + 1) → ι) :
    Function.Injective (fun w₂ : Fin m → ι ↦ wordAppendBottom w₁ w₂) :=
  fun _ _ h ↦ (wordAppendBottom_inj.mp h).2

private theorem wordAppendBottom_comp_swap_castLE (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι)
    (j k : Fin (n + 1)) :
    wordAppendBottom w₁ w₂ ∘ Equiv.swap (Fin.castLE (by omega) j) (Fin.castLE (by omega) k) =
      wordAppendBottom (w₁ ∘ Equiv.swap j k) w₂ := by
  funext x
  have hcast : Fin.cast (Nat.add_right_comm n 1 m).symm
      (Equiv.swap (Fin.castLE (by omega) j) (Fin.castLE (by omega) k) x) =
      Equiv.swap (Fin.castAdd m j) (Fin.castAdd m k)
        (Fin.cast (Nat.add_right_comm n 1 m).symm x) := by
    have hj : Fin.cast (Nat.add_right_comm n 1 m).symm (Fin.castLE (by omega) j) =
        Fin.castAdd m j := Fin.ext (by simp)
    have hk : Fin.cast (Nat.add_right_comm n 1 m).symm (Fin.castLE (by omega) k) =
        Fin.castAdd m k := Fin.ext (by simp)
    rw [← hj, ← hk]
    exact (Fin.castOrderIso (Nat.add_right_comm n 1 m).symm).toEquiv.injective.map_swap _ _ _
  rw [Function.comp_apply, wordAppendBottom_def, Function.comp_apply, hcast,
    ← Function.comp_apply (f := Fin.append w₁ w₂), Fin.append_comp_swap_castAdd,
    wordAppendBottom_def, Function.comp_apply]
end WordAppendBottom

section BlockIntertwining
variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n m : ℕ}

private theorem jimbo_hom_lmapDomain_eq {k l : ℕ} (q : Rˣ) (φ : BraidGroup k →* BraidGroup l)
    (f : (Fin k → ι) → (Fin l → ι))
    (hgen : ∀ i : Fin (k - 1), ∀ w : Fin k → ι,
      (jimbo ι q (φ (BraidGroup.sigma i)) : Module.End R ((Fin l → ι) →₀ R)) (single (f w) 1) =
        lmapDomain R R f
          ((jimbo ι q (BraidGroup.sigma i) : Module.End R ((Fin k → ι) →₀ R)) (single w 1)))
    (b : BraidGroup k) (v : (Fin k → ι) →₀ R) :
    (jimbo ι q (φ b) : Module.End R ((Fin l → ι) →₀ R)) (lmapDomain R R f v) =
      lmapDomain R R f ((jimbo ι q b : Module.End R ((Fin k → ι) →₀ R)) v) := by
  induction b using BraidGroup.sigma_induction_on generalizing v with
  | sigma i =>
    have hcomp :
        (jimbo ι q (φ (BraidGroup.sigma i)) : Module.End R ((Fin l → ι) →₀ R)).comp
            (lmapDomain R R f) =
          (lmapDomain R R f).comp
            (jimbo ι q (BraidGroup.sigma i) : Module.End R ((Fin k → ι) →₀ R)) := by
      ext w : 2
      simpa only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single] using
        hgen i w
    exact DFunLike.congr_fun hcomp v
  | one => simp
  | mul b c hb hc => simp only [map_mul, Units.val_mul, mul_apply_eq_comp, hc, hb]
  | inv b hb =>
    have h := congrArg
      (fun x ↦ (((jimbo ι q (φ b))⁻¹ : (Module.End R ((Fin l → ι) →₀ R))ˣ) :
        Module.End R ((Fin l → ι) →₀ R)) x)
      (hb ((((jimbo ι q b)⁻¹ : (Module.End R ((Fin k → ι) →₀ R))ˣ) :
        Module.End R ((Fin k → ι) →₀ R)) v))
    simpa only [map_inv, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel,
      mul_inv_cancel, Units.val_one, one_apply_eq_self] using h.symm

private theorem mapDomain_block_apply {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (v : α →₀ R) (u : α) (y : β) (P : Prop) [Decidable P]
    (hP : P → y = f u) (hnP : ¬ P → ∀ x, f x ≠ y) :
    mapDomain f v y = if P then v u else 0 := by
  split_ifs with h
  · rw [hP h]; exact mapDomain_apply_of_injective hf v u
  · apply mapDomain_of_notMem_range; rintro ⟨x, hx⟩; exact hnP h x hx

/-- Bottom-block intertwining of `jimbo` along `BraidGroup.castAdd m` on `wordAppendBottom`. -/
@[simp↓]
theorem jimbo_castAdd_lmapDomain_wordAppendBottom (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₂ : Fin m → ι) (v : (Fin (n + 1) → ι) →₀ R) :
    (jimbo ι q (BraidGroup.castAdd m b₁) : Module.End R ((Fin (n + m + 1) → ι) →₀ R))
        (lmapDomain R R (fun w₁ ↦ wordAppendBottom w₁ w₂) v) =
      lmapDomain R R (fun w₁ ↦ wordAppendBottom w₁ w₂)
        ((jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) v) := by
  refine jimbo_hom_lmapDomain_eq q (BraidGroup.castAdd m) (fun w₁ ↦ wordAppendBottom w₁ w₂)
    (fun i w₁ ↦ ?_) b₁ v
  classical
  have hj : BraidGroup.strand (n := n + m + 1) (Fin.castAdd m i) =
      Fin.castLE (by omega) (BraidGroup.strand (n := n + 1) i) := Fin.ext (by simp)
  have hk : BraidGroup.strandSucc (n := n + m + 1) (Fin.castAdd m i) =
      Fin.castLE (by omega) (BraidGroup.strandSucc (n := n + 1) i) := Fin.ext (by simp)
  simp only [BraidGroup.castAdd_sigma, jimbo_sigma, jimboUnit_val, hj, hk,
    jimboGenerator_single_one, wordAppendBottom_castLE, wordAppendBottom_comp_swap_castLE]
  split_ifs <;> simp only [map_add, map_smul, lmapDomain_apply, mapDomain_single]

/-- Basis-word form of bottom-block intertwining along `BraidGroup.castAdd m`. -/
@[simp]
theorem jimbo_castAdd_single_wordAppendBottom (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₁ : Fin (n + 1) → ι) (w₂ : Fin m → ι) (c : R) :
    (jimbo ι q (BraidGroup.castAdd m b₁) : Module.End R ((Fin (n + m + 1) → ι) →₀ R))
        (single (wordAppendBottom w₁ w₂) c) =
      mapDomain (fun u₁ ↦ wordAppendBottom u₁ w₂)
        ((jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) (single w₁ c)) := by
  simpa only [lmapDomain_apply, mapDomain_single] using
    jimbo_castAdd_lmapDomain_wordAppendBottom q b₁ w₂ (single w₁ c)

/-- Matrix-coefficient formula for bottom-block intertwining along `BraidGroup.castAdd m`. -/
@[simp↓]
theorem jimbo_castAdd_single_wordAppendBottom_apply (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₁ u₁ : Fin (n + 1) → ι) (w₂ u₂ : Fin m → ι) (c : R) :
    (jimbo ι q (BraidGroup.castAdd m b₁) : Module.End R ((Fin (n + m + 1) → ι) →₀ R))
        (single (wordAppendBottom w₁ w₂) c) (wordAppendBottom u₁ u₂) =
      if w₂ = u₂ then
        (jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) (single w₁ c) u₁
      else 0 := by
  classical
  rw [jimbo_castAdd_single_wordAppendBottom]
  exact mapDomain_block_apply _ (wordAppendBottom_left_injective w₂) _ u₁ _ (w₂ = u₂)
    (fun h ↦ h ▸ rfl) (fun h _ hx ↦ h (wordAppendBottom_inj.mp hx).2)

/-- Cast-free bottom-block intertwining for `BraidGroup.castAdd m (BraidGroup.strandIncl b₁)`. -/
@[simp↓]
theorem jimbo_castAdd_strandIncl_lmapDomain_append (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₂ : Fin (m + 1) → ι) (v : (Fin (n + 1) → ι) →₀ R) :
    (jimbo ι q (BraidGroup.castAdd m (BraidGroup.strandIncl b₁)) :
        Module.End R ((Fin ((n + 1) + (m + 1)) → ι) →₀ R))
        (lmapDomain R R (fun w₁ ↦ Fin.append w₁ w₂) v) =
      lmapDomain R R (fun w₁ ↦ Fin.append w₁ w₂)
        ((jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) v) := by
  refine jimbo_hom_lmapDomain_eq (k := n + 1) (l := (n + 1) + (m + 1)) q
    ((BraidGroup.castAdd m).comp BraidGroup.strandIncl)
    (fun w₁ ↦ Fin.append (m := n + 1) (n := m + 1) w₁ w₂) (fun i w₁ ↦ ?_) b₁ v
  classical
  have hj : BraidGroup.strand (n := (n + 1) + m + 1) (Fin.castAdd m i.castSucc) =
      Fin.castAdd (m + 1) (BraidGroup.strand (n := n + 1) i) := Fin.ext (by simp)
  have hk : BraidGroup.strandSucc (n := (n + 1) + m + 1) (Fin.castAdd m i.castSucc) =
      Fin.castAdd (m + 1) (BraidGroup.strandSucc (n := n + 1) i) := Fin.ext (by simp)
  simp only [MonoidHom.comp_apply, BraidGroup.strandIncl_sigma, BraidGroup.castAdd_sigma,
    jimbo_sigma, jimboUnit_val, hj, hk, jimboGenerator_single_one, Fin.append_left,
    Fin.append_comp_swap_castAdd]
  split_ifs <;> simp only [map_add, map_smul, lmapDomain_apply, mapDomain_single]

/-- Basis-word form of cast-free disjoint-block intertwining on `Fin.append w₁ w₂`. -/
@[simp]
theorem jimbo_castAdd_strandIncl_single_append (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₁ : Fin (n + 1) → ι) (w₂ : Fin (m + 1) → ι) (c : R) :
    (jimbo ι q (BraidGroup.castAdd m (BraidGroup.strandIncl b₁)) :
        Module.End R ((Fin ((n + 1) + (m + 1)) → ι) →₀ R))
        (single (Fin.append (m := n + 1) (n := m + 1) w₁ w₂) c) =
      mapDomain (fun u₁ ↦ Fin.append (m := n + 1) (n := m + 1) u₁ w₂)
        ((jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) (single w₁ c)) := by
  simpa only [lmapDomain_apply, mapDomain_single] using
    jimbo_castAdd_strandIncl_lmapDomain_append q b₁ w₂ (single w₁ c)

/-- Matrix-coefficient form of cast-free disjoint-block intertwining on `Fin.append w₁ w₂`. -/
@[simp↓]
theorem jimbo_castAdd_strandIncl_single_append_apply (q : Rˣ) (b₁ : BraidGroup (n + 1))
    (w₁ u₁ : Fin (n + 1) → ι) (w₂ u₂ : Fin (m + 1) → ι) (c : R) :
    (jimbo ι q (BraidGroup.castAdd m (BraidGroup.strandIncl b₁)) :
        Module.End R ((Fin ((n + 1) + (m + 1)) → ι) →₀ R))
        (single (Fin.append (m := n + 1) (n := m + 1) w₁ w₂) c)
        (Fin.append (m := n + 1) (n := m + 1) u₁ u₂) =
      if w₂ = u₂ then
        (jimbo ι q b₁ : Module.End R ((Fin (n + 1) → ι) →₀ R)) (single w₁ c) u₁
      else 0 := by
  classical
  rw [jimbo_castAdd_strandIncl_single_append]
  exact mapDomain_block_apply _
    (fun _ _ h ↦ funext fun i ↦ by simpa only [Fin.append_left] using congrFun h (Fin.castAdd _ i))
    _ u₁ _ (w₂ = u₂) (fun h ↦ h ▸ rfl) fun h _ hx ↦ h (funext fun j ↦ by
      simpa only [Fin.append_right] using congrFun hx (Fin.natAdd (n + 1) j))

/-- Top-block intertwining of `jimbo` along `BraidGroup.natAdd n` on `Fin.append w₁ w₂`. -/
@[simp↓]
theorem jimbo_natAdd_lmapDomain_append (q : Rˣ) (b₂ : BraidGroup (m + 1))
    (w₁ : Fin n → ι) (v : (Fin (m + 1) → ι) →₀ R) :
    (jimbo ι q (BraidGroup.natAdd n b₂) : Module.End R ((Fin (n + (m + 1)) → ι) →₀ R))
        (lmapDomain R R (fun w₂ ↦ Fin.append w₁ w₂) v) =
      lmapDomain R R (fun w₂ ↦ Fin.append w₁ w₂)
        ((jimbo ι q b₂ : Module.End R ((Fin (m + 1) → ι) →₀ R)) v) := by
  refine jimbo_hom_lmapDomain_eq (k := m + 1) (l := n + (m + 1)) q
    (BraidGroup.natAdd (m := m) n) (fun w₂ ↦ Fin.append (m := n) (n := m + 1) w₁ w₂)
    (fun i w₂ ↦ ?_) b₂ v
  classical
  have hj : BraidGroup.strand (n := n + m + 1) (Fin.natAdd n i) =
      Fin.natAdd n (BraidGroup.strand (n := m + 1) i) := Fin.ext (by simp)
  have hk : BraidGroup.strandSucc (n := n + m + 1) (Fin.natAdd n i) =
      Fin.natAdd n (BraidGroup.strandSucc (n := m + 1) i) := Fin.ext (by simp; omega)
  simp only [BraidGroup.natAdd_sigma, jimbo_sigma, jimboUnit_val, hj, hk,
    jimboGenerator_single_one, Fin.append_right, Fin.append_comp_swap_natAdd]
  split_ifs <;> simp only [map_add, map_smul, lmapDomain_apply, mapDomain_single]

/-- Basis-word form of top-block intertwining along `BraidGroup.natAdd n`. -/
@[simp]
theorem jimbo_natAdd_single_append (q : Rˣ) (b₂ : BraidGroup (m + 1))
    (w₁ : Fin n → ι) (w₂ : Fin (m + 1) → ι) (c : R) :
    (jimbo ι q (BraidGroup.natAdd n b₂) : Module.End R ((Fin (n + (m + 1)) → ι) →₀ R))
        (single (Fin.append (m := n) (n := m + 1) w₁ w₂) c) =
      mapDomain (fun u₂ ↦ Fin.append (m := n) (n := m + 1) w₁ u₂)
        ((jimbo ι q b₂ : Module.End R ((Fin (m + 1) → ι) →₀ R)) (single w₂ c)) := by
  simpa only [lmapDomain_apply, mapDomain_single] using
    jimbo_natAdd_lmapDomain_append q b₂ w₁ (single w₂ c)

/-- Matrix-coefficient formula for top-block intertwining along `BraidGroup.natAdd n`. -/
@[simp↓]
theorem jimbo_natAdd_single_append_apply (q : Rˣ) (b₂ : BraidGroup (m + 1))
    (w₁ u₁ : Fin n → ι) (w₂ u₂ : Fin (m + 1) → ι) (c : R) :
    (jimbo ι q (BraidGroup.natAdd n b₂) : Module.End R ((Fin (n + (m + 1)) → ι) →₀ R))
        (single (Fin.append (m := n) (n := m + 1) w₁ w₂) c)
        (Fin.append (m := n) (n := m + 1) u₁ u₂) =
      if w₁ = u₁ then
        (jimbo ι q b₂ : Module.End R ((Fin (m + 1) → ι) →₀ R)) (single w₂ c) u₂
      else 0 := by
  classical
  rw [jimbo_natAdd_single_append]
  exact mapDomain_block_apply _
    (fun _ _ h ↦ funext fun j ↦ by simpa only [Fin.append_right] using congrFun h (Fin.natAdd _ j))
    _ u₂ _ (w₁ = u₁) (fun h ↦ h ▸ rfl) fun h _ hx ↦ h (funext fun i ↦ by
      simpa only [Fin.append_left] using congrFun hx (Fin.castAdd (m + 1) i))
end BlockIntertwining

section WeightedTraceFactorization
variable {R : Type*} [CommRing R] {N n m : ℕ}

/-- **Disjoint-block multiplicativity of the weighted Jimbo trace**: placing $b_1 \in B_{n+1}$ and
$b_2 \in B_{m+1}$ on disjoint blocks factors `jimboWeightedTrace` as a product. -/
theorem jimboWeightedTrace_castAdd_strandIncl_mul_natAdd (q : Rˣ)
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    jimboWeightedTrace (N := N) q
        (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂) =
      jimboWeightedTrace (N := N) q b₁ * jimboWeightedTrace (N := N) q b₂ := by
  classical
  rw [jimboWeightedTrace_eq_sum]
  change (∑ w : Fin ((n + 1) + (m + 1)) → Fin N,
      (jimbo (Fin N) q
        (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂) :
          Module.End R ((Fin ((n + 1) + (m + 1)) → Fin N) →₀ R))
        (single w 1) w * ∏ i, jimboWeight q (w i)) =
    jimboWeightedTrace (N := N) q b₁ * jimboWeightedTrace (N := N) q b₂
  rw [← (Fin.appendEquiv (n + 1) (m + 1) (α := Fin N)).sum_comp]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hdiag (w₁ : Fin (n + 1) → Fin N) (w₂ : Fin (m + 1) → Fin N) :
      (jimbo (Fin N) q
        (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂) :
          Module.End R ((Fin ((n + 1) + (m + 1)) → Fin N) →₀ R))
          (single (Fin.append (m := n + 1) (n := m + 1) w₁ w₂) 1)
          (Fin.append (m := n + 1) (n := m + 1) w₁ w₂) =
        (jimbo (Fin N) q b₁ : Module.End R ((Fin (n + 1) → Fin N) →₀ R)) (single w₁ 1) w₁ *
          (jimbo (Fin N) q b₂ : Module.End R ((Fin (m + 1) → Fin N) →₀ R)) (single w₂ 1) w₂ := by
    rw [map_mul, Units.val_mul, mul_apply_eq_comp, jimbo_natAdd_single_append,
      ← lmapDomain_apply (R := R) (M := R)]
    let v₂ := (jimbo (Fin N) q b₂ : Module.End R ((Fin (m + 1) → Fin N) →₀ R)) (single w₂ 1)
    change (jimbo (Fin N) q (BraidGroup.castAdd m (BraidGroup.strandIncl b₁)) :
        Module.End R ((Fin ((n + 1) + (m + 1)) → Fin N) →₀ R))
        (lmapDomain R R (fun u₂ ↦ Fin.append w₁ u₂) v₂)
        (Fin.append (m := n + 1) (n := m + 1) w₁ w₂) =
      (jimbo (Fin N) q b₁ : Module.End R ((Fin (n + 1) → Fin N) →₀ R)) (single w₁ 1) w₁ * v₂ w₂
    conv_lhs => rw [← univ_sum_single v₂, map_sum, map_sum, Finset.sum_apply']
    simp only [lmapDomain_apply, mapDomain_single, jimbo_castAdd_strandIncl_single_append_apply]
    rw [Finset.sum_eq_single w₂]
    · simp only [↓reduceIte]
      rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    · exact fun u₂ _ hu₂ ↦ ite_eq_right hu₂
    · exact fun hnot ↦ absurd (Finset.mem_univ w₂) hnot
  rw [jimboWeightedTrace_eq_sum, jimboWeightedTrace_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [hdiag w₁ w₂, Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]; ring

private theorem castAdd_succ_eq_strandIncl_castAdd {k : ℕ} (r : ℕ) (b : BraidGroup (k + 1)) :
    BraidGroup.castAdd (r + 1) b = BraidGroup.strandIncl (BraidGroup.castAdd r b) := by
  have h : BraidGroup.castAdd (n := k) (r + 1) =
      BraidGroup.strandIncl.comp (BraidGroup.castAdd r) :=
    BraidGroup.hom_ext fun i ↦ by
      rw [BraidGroup.castAdd_sigma, MonoidHom.comp_apply, BraidGroup.castAdd_sigma,
        BraidGroup.strandIncl_sigma]; rfl
  exact DFunLike.congr_fun h b

private theorem natAdd_strandIncl_eq_strandIncl_natAdd (k : ℕ) {r : ℕ} (b : BraidGroup (r + 1)) :
    BraidGroup.natAdd k (BraidGroup.strandIncl b) =
      BraidGroup.strandIncl (BraidGroup.natAdd k b) := by
  have h : (BraidGroup.natAdd k (m := r + 1)).comp BraidGroup.strandIncl =
      BraidGroup.strandIncl.comp (BraidGroup.natAdd k) :=
    BraidGroup.hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, BraidGroup.strandIncl_sigma,
        BraidGroup.natAdd_sigma, BraidGroup.natAdd_sigma, BraidGroup.strandIncl_sigma]; congr 1
  exact DFunLike.congr_fun h b

/-- **Shared-strand $\delta_N(q)$-factorization of the weighted Jimbo trace**:
$\delta_N(q) \, \mathrm{tr}_N^{\mathrm{wt}}(q, \iota_m^-(b_1) \cdot \iota_n^+(b_2)) =
\mathrm{tr}_N^{\mathrm{wt}}(q, b_1) \cdot \mathrm{tr}_N^{\mathrm{wt}}(q, b_2)$. -/
theorem sum_jimboWeight_mul_jimboWeightedTrace_castAdd_mul_natAdd (q : Rˣ)
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    (∑ a : Fin N, jimboWeight q a) *
        jimboWeightedTrace (N := N) q (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂) =
      jimboWeightedTrace (N := N) q b₁ * jimboWeightedTrace (N := N) q b₂ := by
  induction m with
  | zero =>
    have hb₂ : b₂ = 1 := BraidGroup.eq_one_of_le_one le_rfl b₂
    have hcast : BraidGroup.castAdd 0 b₁ = b₁ := by
      have h : BraidGroup.castAdd (n := n) 0 = MonoidHom.id _ :=
        BraidGroup.hom_ext fun i ↦ by rw [BraidGroup.castAdd_sigma, MonoidHom.id_apply]; rfl
      exact DFunLike.congr_fun h b₁
    rw [hb₂, map_one, mul_one, hcast, jimboWeightedTrace_one, pow_one, mul_comm]
  | succ m ih =>
    let δ : R := ∑ a : Fin N, jimboWeight q a
    let z : R := (q : R) - ↑q⁻¹
    let diff (g : BraidGroup (m + 2)) : R :=
      δ * jimboWeightedTrace (N := N) q
        (BraidGroup.castAdd (m + 1) b₁ * BraidGroup.natAdd (m := m + 1) n g) -
        jimboWeightedTrace (N := N) q b₁ * jimboWeightedTrace (N := N) q g
    let φ : MonoidAlgebra R (BraidGroup (m + 2)) →ₗ[R] R :=
      Finsupp.linearCombination R diff ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
    have hφ (g : BraidGroup (m + 2)) (r : R) : φ (MonoidAlgebra.single g r) = r * diff g := by
      simp [φ, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    have hcycle {k : ℕ} (A B : BraidGroup (k + 1)) :
        jimboWeightedTrace (N := N) q
          (BraidGroup.strandIncl A * BraidGroup.sigma (Fin.last k) * BraidGroup.strandIncl B) =
          ↑(q ^ N) * jimboWeightedTrace (N := N) q (A * B) := by
      rw [jimboWeightedTrace_mul_comm q _ (BraidGroup.strandIncl B), ← mul_assoc, ← map_mul,
        jimboWeightedTrace_stabilize, jimboWeightedTrace_mul_comm]
    have hle : BraidGroup.strandSpan R m ⊔ BraidGroup.heckeSkein R z (m + 2) ≤ LinearMap.ker φ := by
      refine sup_le ((BraidGroup.strandSpan_le_iff R).mpr ⟨fun a ↦ ?_, fun a c ↦ ?_⟩)
        ((BraidGroup.heckeSkein_le_iff R z).mpr fun u v j ↦ ?_) <;> rw [LinearMap.mem_ker]
      · rw [hφ, one_mul]; dsimp only [diff]
        rw [castAdd_succ_eq_strandIncl_castAdd, natAdd_strandIncl_eq_strandIncl_natAdd, ← map_mul,
          jimboWeightedTrace_strandIncl, jimboWeightedTrace_strandIncl, ← mul_assoc δ, ih a,
          mul_assoc, sub_self]
      · rw [hφ, one_mul]; dsimp only [diff]
        have hlast : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext (by simp)
        have hprod : BraidGroup.castAdd (m + 1) b₁ * BraidGroup.natAdd (m := m + 1) n
            (BraidGroup.strandIncl a * BraidGroup.sigma (Fin.last m) * BraidGroup.strandIncl c) =
            BraidGroup.strandIncl (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n a) *
              BraidGroup.sigma (Fin.last (n + m)) *
              BraidGroup.strandIncl (BraidGroup.natAdd n c) := by
          rw [castAdd_succ_eq_strandIncl_castAdd, map_mul (BraidGroup.natAdd (m := m + 1) n),
            map_mul (BraidGroup.natAdd (m := m + 1) n), natAdd_strandIncl_eq_strandIncl_natAdd,
            natAdd_strandIncl_eq_strandIncl_natAdd, BraidGroup.natAdd_sigma, hlast, map_mul]
          simp only [mul_assoc]
        rw [hprod, hcycle, hcycle, mul_assoc (BraidGroup.castAdd m b₁), ← map_mul]
        linear_combination (↑(q ^ N) : R) * ih (a * c)
      · rw [BraidGroup.heckeRelator_def, map_sub, map_sub, hφ, hφ, hφ, one_mul, one_mul]
        dsimp only [diff]
        have hsk₁ : jimboWeightedTrace (N := N) q
            (BraidGroup.castAdd (m + 1) b₁ *
              BraidGroup.natAdd (m := m + 1) n (u * BraidGroup.sigma j * v)) =
            jimboWeightedTrace (N := N) q
              (BraidGroup.castAdd (m + 1) b₁ *
                BraidGroup.natAdd (m := m + 1) n (u * (BraidGroup.sigma j)⁻¹ * v)) +
              z * jimboWeightedTrace (N := N) q
                (BraidGroup.castAdd (m + 1) b₁ * BraidGroup.natAdd (m := m + 1) n (u * v)) := by
          simp only [map_mul, map_inv, BraidGroup.natAdd_sigma]
          simpa only [mul_assoc, z] using jimboWeightedTrace_skein (N := N) q
            (BraidGroup.castAdd (m + 1) b₁ * BraidGroup.natAdd (m := m + 1) n u)
            (BraidGroup.natAdd (m := m + 1) n v) (Fin.natAdd n j)
        rw [hsk₁, jimboWeightedTrace_skein (N := N) q u v j]; dsimp only [z]; ring
    rw [BraidGroup.strandSpan_sup_heckeSkein_eq_top, top_le_iff] at hle
    have hb₂ : φ (MonoidAlgebra.single b₂ 1) = 0 := LinearMap.mem_ker.mp (hle ▸ Submodule.mem_top)
    rw [hφ, one_mul] at hb₂; exact sub_eq_zero.mp hb₂
end WeightedTraceFactorization

end PaperLib.KnotTheory

namespace PaperLib.MarkovBraid

open TauCeti TauCeti.MarkovBraid TauCeti.KnotTheory PaperLib.KnotTheory BraidGroup

section RingInvariants
variable {R : Type*} [CommRing R] {N : ℕ}

/-- **Disjoint-union multiplicativity of the writhe-normalized Jimbo trace**. -/
@[simp]
theorem jimboTrace_disjointUnion (β₁ β₂ : MarkovBraid) (q : Rˣ) :
    (β₁.disjointUnion β₂).jimboTrace (N := N) q =
      β₁.jimboTrace (N := N) q * β₂.jimboTrace (N := N) q := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [jimboTrace_def, disjointUnion_mk, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_strandIncl, BraidGroup.exponentSum_natAdd, toAdd_mul, neg_add,
    zpow_add, Units.val_mul, jimboWeightedTrace_castAdd_strandIncl_mul_natAdd]; ring

/-- **Connected-sum $\delta_N(q)$-factorization of the writhe-normalized Jimbo trace**. -/
theorem sum_jimboWeight_mul_jimboTrace_connectedSum (β₁ β₂ : MarkovBraid) (q : Rˣ) :
    (∑ a : Fin N, jimboWeight q a) * (β₁.connectedSum β₂).jimboTrace (N := N) q =
      β₁.jimboTrace (N := N) q * β₂.jimboTrace (N := N) q := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [jimboTrace_def, connectedSum_mk, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_natAdd, toAdd_mul, neg_add, zpow_add, Units.val_mul]
  have htr := sum_jimboWeight_mul_jimboWeightedTrace_castAdd_mul_natAdd (N := N) q b₁ b₂
  linear_combination
    ↑((q ^ N) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₁))) *
      ↑((q ^ N) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₂))) * htr

/-- `twoStrand 0 = (1, 1)` has writhe-normalized Jimbo trace $\delta_N(q)^2$. -/
@[simp]
theorem jimboTrace_twoStrand_zero (q : Rˣ) :
    (twoStrand 0).jimboTrace (N := N) q = (∑ a : Fin N, jimboWeight q a) ^ 2 := by
  rw [twoStrand_def, zpow_zero, jimboTrace_one]

/-- `twoStrand 1 = (1, σ₀)` has writhe-normalized Jimbo trace $\delta_N(q)$. -/
@[simp]
theorem jimboTrace_twoStrand_one (q : Rˣ) :
    (twoStrand 1).jimboTrace (N := N) q = ∑ a : Fin N, jimboWeight q a := by
  rw [show twoStrand 1 =
      ⟨0 + 1, BraidGroup.strandIncl (1 : BraidGroup 1) * BraidGroup.sigma (Fin.last 0)⟩ by
      rw [twoStrand_def, zpow_one, map_one, one_mul]; rfl,
    jimboTrace_stabilize, jimboTrace_one, pow_one]

/-- `twoStrand (-1) = (1, σ₀⁻¹)` has writhe-normalized Jimbo trace $\delta_N(q)$. -/
@[simp]
theorem jimboTrace_twoStrand_neg_one (q : Rˣ) :
    (twoStrand (-1)).jimboTrace (N := N) q = ∑ a : Fin N, jimboWeight q a := by
  rw [show twoStrand (-1) =
      ⟨0 + 1, BraidGroup.strandIncl (1 : BraidGroup 1) * (BraidGroup.sigma (Fin.last 0))⁻¹⟩ by
      rw [twoStrand_def, zpow_neg_one, map_one, one_mul]; rfl,
    jimboTrace_stabilizeInv, jimboTrace_one, pow_one]

/-- Oriented HOMFLY skein relation along the two-strand family `twoStrand m`. -/
theorem jimboTrace_twoStrand_skein (q : Rˣ) (m : ℤ) :
    ↑(q ^ N) * (twoStrand (m + 2)).jimboTrace (N := N) q -
        ↑((q⁻¹) ^ N) * (twoStrand m).jimboTrace (N := N) q =
      ((q : R) - ↑q⁻¹) * (twoStrand (m + 1)).jimboTrace (N := N) q := by
  have hsk := jimboTrace_skein (N := N) q (sigma (n := 2) 0 ^ (m + 1)) 1 (0 : Fin 1)
  rwa [show sigma (n := 2) 0 ^ (m + 1) * sigma 0 * 1 = sigma 0 ^ (m + 2) by group,
    show sigma (n := 2) 0 ^ (m + 1) * (sigma 0)⁻¹ * 1 = sigma 0 ^ m by group, mul_one,
    ← twoStrand_def, ← twoStrand_def, ← twoStrand_def] at hsk

/-- Explicit two-step recurrence for the writhe-normalized Jimbo trace of `twoStrand m`. -/
theorem jimboTrace_twoStrand_add_two (q : Rˣ) (m : ℤ) :
    (twoStrand (m + 2)).jimboTrace (N := N) q =
      ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * (twoStrand (m + 1)).jimboTrace (N := N) q +
        (↑((q⁻¹) ^ N) : R) ^ 2 * (twoStrand m).jimboTrace (N := N) q := by
  have ha : (↑((q⁻¹) ^ N) : R) * ↑(q ^ N) = 1 := by rw [inv_pow]; exact Units.inv_mul _
  linear_combination
    (↑((q⁻¹) ^ N) : R) * jimboTrace_twoStrand_skein (N := N) q m -
      (twoStrand (m + 2)).jimboTrace (N := N) q * ha

/-- **Universal division-free closed-form $\mathfrak{sl}_N$ trace formula for two-strand torus
braids**: $(q + q^{-1}) \mathrm{tr}_N^{\mathrm{norm}}(\beta_2(m); q) =
\delta_N(q)(q^{-1}\delta_N(q) + q^N)(q^{1-N})^m +
\delta_N(q)(q\delta_N(q) - q^N)(-q^{-1-N})^m$ for every $m \in \mathbb{Z}$. -/
theorem add_inv_mul_jimboTrace_twoStrand (q : Rˣ) (m : ℤ) :
    ((q : R) + ↑q⁻¹) * (twoStrand m).jimboTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
          (↑q⁻¹ * (∑ a : Fin N, jimboWeight q a) + ↑(q ^ N)) * ↑((q ^ (1 - (N : ℤ))) ^ m) +
        (∑ a : Fin N, jimboWeight q a) *
          ((q : R) * (∑ a : Fin N, jimboWeight q a) - ↑(q ^ N)) * ↑((-q ^ (-1 - (N : ℤ))) ^ m) := by
  let δ : R := ∑ a : Fin N, jimboWeight q a
  let rp : Rˣ := q ^ (1 - (N : ℤ))
  let rm : Rˣ := -q ^ (-1 - (N : ℤ))
  let L (k : ℤ) : R := ((q : R) + ↑q⁻¹) * (twoStrand k).jimboTrace (N := N) q
  let X (k : ℤ) : R := δ * (↑q⁻¹ * δ + ↑(q ^ N)) * ↑(rp ^ k) +
    δ * ((q : R) * δ - ↑(q ^ N)) * ↑(rm ^ k)
  change L m = X m
  have hq : (q : R) * ↑q⁻¹ = 1 := Units.mul_inv q
  have hqN : (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  have hrp : (rp : R) = ↑((q⁻¹) ^ N) * (q : R) := by
    dsimp only [rp]
    rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, inv_pow, Units.val_mul,
      mul_comm]
  have hrm : (rm : R) = -(↑((q⁻¹) ^ N) * ↑q⁻¹) := by
    dsimp only [rm]
    rw [Units.val_neg, show (-1 - (N : ℤ) : ℤ) = -1 + -(N : ℤ) by omega, zpow_add, zpow_neg_one,
      zpow_neg, zpow_natCast, inv_pow, Units.val_mul, mul_comm]
  have h0 : L 0 = X 0 := by
    dsimp only [L, X, δ]; rw [jimboTrace_twoStrand_zero, zpow_zero, zpow_zero, Units.val_one]; ring
  have h1 : L 1 = X 1 := by
    dsimp only [L, X, δ]; rw [jimboTrace_twoStrand_one, zpow_one, zpow_one, hrp, hrm]
    linear_combination (∑ a : Fin N, jimboWeight q a) * ((q : R) + ↑q⁻¹) * (-hqN)
  have heig_p : (rp : R) ^ 2 =
      ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * (rp : R) + (↑((q⁻¹) ^ N) : R) ^ 2 := by
    rw [hrp]; linear_combination (↑((q⁻¹) ^ N) : R) ^ 2 * hq
  have heig_m : (rm : R) ^ 2 =
      ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * (rm : R) + (↑((q⁻¹) ^ N) : R) ^ 2 := by
    rw [hrm]; linear_combination (↑((q⁻¹) ^ N) : R) ^ 2 * hq
  have hrecL (k : ℤ) :
      L (k + 2) = ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * L (k + 1) + (↑((q⁻¹) ^ N) : R) ^ 2 * L k := by
    dsimp only [L]; rw [jimboTrace_twoStrand_add_two]; ring
  have hrecX (k : ℤ) :
      X (k + 2) = ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * X (k + 1) + (↑((q⁻¹) ^ N) : R) ^ 2 * X k := by
    dsimp only [X]
    have hp (u : Rˣ) : (↑(u ^ (k + 2)) : R) = ↑(u ^ k) * (u : R) ^ 2 ∧
        (↑(u ^ (k + 1)) : R) = ↑(u ^ k) * (u : R) :=
      ⟨by rw [zpow_add, Units.val_mul, zpow_two, Units.val_mul, sq],
       by rw [zpow_add_one, Units.val_mul]⟩
    rw [(hp rp).1, (hp rp).2, (hp rm).1, (hp rm).2, heig_p, heig_m]; ring
  have hfwd (n : ℕ) : L n = X n ∧ L (n + 1) = X (n + 1) := by
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_add_one] using ih.2, ?_⟩
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; omega, hrecL, hrecX, ih.1, ih.2]
  have hbwd (n : ℕ) : L (-n) = X (-n) ∧ L (-n + 1) = X (-n + 1) := by
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have hk1 : -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) := by push_cast; omega
      have hk2 : -(↑(n + 1) : ℤ) + 2 = -(n : ℤ) + 1 := by push_cast; omega
      refine ⟨?_, by rw [hk1]; exact ih.1⟩
      have hL := hrecL (-(↑(n + 1) : ℤ)); have hX := hrecX (-(↑(n + 1) : ℤ))
      rw [hk2, hk1, ih.1, ih.2] at hL; rw [hk2, hk1] at hX
      have hdiff : (↑((q⁻¹) ^ N) : R) ^ 2 * (L (-(↑(n + 1) : ℤ)) - X (-(↑(n + 1) : ℤ))) = 0 := by
        linear_combination -hL + hX
      have hmul := congrArg ((↑(q ^ N) : R) ^ 2 * ·) hdiff
      have hunit : (↑(q ^ N) : R) ^ 2 * (↑((q⁻¹) ^ N) : R) ^ 2 = 1 := by
        linear_combination ((↑(q ^ N) : R) * ↑((q⁻¹) ^ N) + 1) * hqN
      rw [mul_zero, ← mul_assoc, hunit, one_mul] at hmul; exact sub_eq_zero.mp hmul
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact (hfwd n).1
  · exact (hbwd n).1

/-- Writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of the positive Hopf link `twoStrand 2`. -/
theorem jimboTrace_twoStrand_two (q : Rˣ) :
    (twoStrand 2).jimboTrace (N := N) q =
      ↑((q⁻¹) ^ N) * ((q : R) - ↑q⁻¹) * (∑ a : Fin N, jimboWeight q a) +
        (↑((q⁻¹) ^ N) : R) ^ 2 * (∑ a : Fin N, jimboWeight q a) ^ 2 := by
  simpa only [zero_add, jimboTrace_twoStrand_one, jimboTrace_twoStrand_zero] using
    jimboTrace_twoStrand_add_two (N := N) q 0

/-- Writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of the negative Hopf link `twoStrand (-2)`. -/
theorem jimboTrace_twoStrand_neg_two (q : Rˣ) :
    (twoStrand (-2)).jimboTrace (N := N) q =
      -↑(q ^ N) * ((q : R) - ↑q⁻¹) * (∑ a : Fin N, jimboWeight q a) +
        (↑(q ^ N) : R) ^ 2 * (∑ a : Fin N, jimboWeight q a) ^ 2 := by
  have hsk := jimboTrace_twoStrand_skein (N := N) q (-2)
  rw [show (-2 : ℤ) + 2 = 0 by omega, show (-2 : ℤ) + 1 = -1 by omega,
    jimboTrace_twoStrand_zero, jimboTrace_twoStrand_neg_one] at hsk
  have ha : (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  linear_combination -(↑(q ^ N) : R) * hsk - (twoStrand (-2)).jimboTrace (N := N) q * ha

/-- At $N = 1$, the writhe-normalized Jimbo trace of `twoStrand 2` collapses to $1$. -/
theorem jimboTrace_twoStrand_two_one_color (q : Rˣ) : (twoStrand 2).jimboTrace (N := 1) q = 1 := by
  rw [jimboTrace_twoStrand_two, show (∑ a : Fin 1, jimboWeight q a) = 1 by simp [jimboWeight_def],
    pow_one]
  linear_combination (1 : R) * Units.mul_inv q

/-- At $N = 1$, the writhe-normalized Jimbo trace of `twoStrand (-2)` collapses to $1$. -/
theorem jimboTrace_twoStrand_neg_two_one_color (q : Rˣ) :
    (twoStrand (-2)).jimboTrace (N := 1) q = 1 := by
  rw [jimboTrace_twoStrand_neg_two,
    show (∑ a : Fin 1, jimboWeight q a) = 1 by simp [jimboWeight_def], pow_one]
  linear_combination (1 : R) * Units.mul_inv q

/-- At $N = 1$, the writhe-normalized Jimbo trace of `twoStrand 0` collapses to $1$. -/
theorem jimboTrace_twoStrand_zero_one_color (q : Rˣ) :
    (twoStrand 0).jimboTrace (N := 1) q = 1 := by
  rw [jimboTrace_twoStrand_zero]; simp [jimboWeight_def]

/-- **Sharpness of $N \ge 2$ on Hopf links**: for every $N \ge 2$, at $R = \mathbb{Q}$ and $q = 2$,
the $N$-colour writhe-normalized Jimbo traces of `twoStrand 2`, `twoStrand (-2)`, and `twoStrand 0`
are pairwise distinct. -/
theorem jimboTrace_hopf_pairwise_ne (hN : 2 ≤ N) :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    (twoStrand 2).jimboTrace (N := N) q ≠ (twoStrand (-2)).jimboTrace (N := N) q ∧
      (twoStrand 2).jimboTrace (N := N) q ≠ (twoStrand 0).jimboTrace (N := N) q ∧
      (twoStrand (-2)).jimboTrace (N := N) q ≠ (twoStrand 0).jimboTrace (N := N) q := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  change (twoStrand 2).jimboTrace (N := N) q ≠ (twoStrand (-2)).jimboTrace (N := N) q ∧
    (twoStrand 2).jimboTrace (N := N) q ≠ (twoStrand 0).jimboTrace (N := N) q ∧
    (twoStrand (-2)).jimboTrace (N := N) q ≠ (twoStrand 0).jimboTrace (N := N) q
  let δ : ℚ := ∑ a : Fin N, jimboWeight q a
  have hq_val : (q : ℚ) = 2 := rfl
  have hpos_pow : (0 : ℚ) < (↑((q⁻¹) ^ N) : ℚ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hq_val]; positivity
  have hlt_one : (↑((q⁻¹) ^ N) : ℚ) < 1 := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hq_val]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hgt_one : (1 : ℚ) < ↑(q ^ N) := by
    rw [Units.val_pow_eq_pow_val, hq_val]; exact one_lt_pow₀ (by norm_num) (by omega)
  have h2N_ge : (4 : ℚ) ≤ ↑(q ^ N) := by
    rw [Units.val_pow_eq_pow_val, hq_val]
    exact le_trans (by norm_num : (4 : ℚ) ≤ (2 : ℚ) ^ 2) (pow_le_pow_right₀ (by norm_num) hN)
  have ha : (↑(q ^ N) : ℚ) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  have hs := jimboWeight_sum (N := N) q
  have hδ2_pos : (0 : ℚ) < δ ^ 2 - 1 := by
    have hs' : (3 / 2 : ℚ) * δ = ↑(q ^ N) - ↑((q⁻¹) ^ N) := by
      dsimp only [δ]; rwa [show ((q : ℚ) - ↑q⁻¹) = 3 / 2 by
        rw [Units.val_inv_eq_inv_val, hq_val]; norm_num] at hs
    have hδ_gt : (1 : ℚ) < δ := by nlinarith
    nlinarith [hδ_gt]
  have ht2 : (twoStrand 2).jimboTrace (N := N) q = 1 + (↑((q⁻¹) ^ N) : ℚ) ^ 2 * (δ ^ 2 - 1) := by
    rw [jimboTrace_twoStrand_two]; dsimp only [δ]; linear_combination (↑((q⁻¹) ^ N) : ℚ) * hs + ha
  have htn2 : (twoStrand (-2)).jimboTrace (N := N) q = 1 + (↑(q ^ N) : ℚ) ^ 2 * (δ ^ 2 - 1) := by
    rw [jimboTrace_twoStrand_neg_two]; dsimp only [δ]; linear_combination -(↑(q ^ N) : ℚ) * hs + ha
  have ht0 : (twoStrand 0).jimboTrace (N := N) q = 1 + (δ ^ 2 - 1) := by
    rw [jimboTrace_twoStrand_zero]; dsimp only [δ]; ring
  have hlt1 : (twoStrand 2).jimboTrace (N := N) q < (twoStrand 0).jimboTrace (N := N) q := by
    rw [ht2, ht0]
    have hsq_lt : (↑((q⁻¹) ^ N) : ℚ) ^ 2 < 1 := pow_lt_one₀ (le_of_lt hpos_pow) hlt_one (by decide)
    nlinarith [hsq_lt]
  have hlt2 : (twoStrand 0).jimboTrace (N := N) q < (twoStrand (-2)).jimboTrace (N := N) q := by
    rw [ht0, htn2]
    have hsq_gt : (1 : ℚ) < (↑(q ^ N) : ℚ) ^ 2 := one_lt_pow₀ hgt_one (by decide)
    nlinarith [hsq_gt]
  exact ⟨(hlt1.trans hlt2).ne, hlt1.ne, hlt2.ne'⟩

/-- Writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of the right-handed trefoil `twoStrand 3`. -/
theorem jimboTrace_twoStrand_three (q : Rˣ) :
    (twoStrand 3).jimboTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
        ((↑((q⁻¹) ^ N) : R) ^ 2 * (((q : R) - ↑q⁻¹) ^ 2 + 2) - (↑((q⁻¹) ^ N) : R) ^ 4) := by
  have h3 := jimboTrace_twoStrand_add_two (N := N) q 1
  rw [show (1 : ℤ) + 2 = 3 by omega, show (1 : ℤ) + 1 = 2 by omega,
    jimboTrace_twoStrand_two, jimboTrace_twoStrand_one] at h3
  rw [h3]
  have ha : (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  linear_combination
    (↑((q⁻¹) ^ N) : R) ^ 3 * (∑ a : Fin N, jimboWeight q a) * jimboWeight_sum (N := N) q +
      (↑((q⁻¹) ^ N) : R) ^ 2 * (∑ a : Fin N, jimboWeight q a) * ha

/-- Writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of the left-handed trefoil `twoStrand (-3)`. -/
theorem jimboTrace_twoStrand_neg_three (q : Rˣ) :
    (twoStrand (-3)).jimboTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
        ((↑(q ^ N) : R) ^ 2 * (((q : R) - ↑q⁻¹) ^ 2 + 2) - (↑(q ^ N) : R) ^ 4) := by
  have hsk := jimboTrace_twoStrand_skein (N := N) q (-3)
  rw [show (-3 : ℤ) + 2 = -1 by omega, show (-3 : ℤ) + 1 = -2 by omega,
    jimboTrace_twoStrand_neg_one, jimboTrace_twoStrand_neg_two] at hsk
  have ha : (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  linear_combination
    -(↑(q ^ N) : R) * hsk -
      (↑(q ^ N) : R) ^ 3 * (∑ a : Fin N, jimboWeight q a) * jimboWeight_sum (N := N) q +
      (-(twoStrand (-3)).jimboTrace (N := N) q +
        (↑(q ^ N) : R) ^ 2 * (∑ a : Fin N, jimboWeight q a)) * ha

/-- Writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of `figureEightBraid` in HOMFLY skein form. -/
theorem jimboTrace_figureEightBraid (q : Rˣ) :
    figureEightBraid.jimboTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
        (↑(q ^ (2 * N)) + ↑((q⁻¹) ^ (2 * N)) - ((q : R) - ↑q⁻¹) ^ 2 - 1) := by
  have hsk := jimboTrace_skein (N := N) (n := 2) q (sigma 0) (sigma 0 * (sigma 1)⁻¹) 1
  have hpos_braid : sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      sigma 1 * (BraidGroup.strandIncl (sigma (n := 2) 0) * sigma (Fin.last 1)) * (sigma 1)⁻¹ := by
    rw [show BraidGroup.strandIncl (sigma (n := 2) 0) = sigma (n := 3) 0 by
        rw [strandIncl_sigma]; rfl,
      show sigma (n := 3) (Fin.last 1) = sigma 1 from rfl,
      show sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
        (sigma 0 * sigma 1 * sigma 0) * (sigma 1)⁻¹ by group, sigma_braid (Or.inl rfl)]; group
  have hpos : jimboTrace (N := N) ⟨2, sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ q =
      ∑ a : Fin N, jimboWeight q a := by
    rw [hpos_braid, jimboTrace_conj, jimboTrace_stabilize, ← zpow_one (sigma (n := 2) 0),
      ← twoStrand_def, jimboTrace_twoStrand_one]
  have hneg : jimboTrace (N := N) ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹)⟩ q =
      figureEightBraid.jimboTrace (N := N) q := by rw [figureEightBraid_def]; congr 1; group
  have hzero : jimboTrace (N := N) ⟨2, sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹)⟩ q =
      (twoStrand 2).jimboTrace (N := N) q := by
    have hb : sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹) =
        BraidGroup.strandIncl (sigma (n := 2) 0 ^ (2 : ℤ)) * (sigma (Fin.last 1))⁻¹ := by
      rw [map_zpow, strandIncl_sigma]
      change sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹) = sigma 0 ^ (2 : ℤ) * (sigma 1)⁻¹
      rw [zpow_two, mul_assoc]
    rw [hb, jimboTrace_stabilizeInv, ← twoStrand_def]
  rw [hpos, hneg, hzero, jimboTrace_twoStrand_two] at hsk
  have ha : (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) = 1 := by rw [inv_pow]; exact Units.mul_inv _
  rw [show (↑(q ^ (2 * N)) : R) = (↑(q ^ N) : R) ^ 2 by
      rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val],
    show (↑((q⁻¹) ^ (2 * N)) : R) = (↑((q⁻¹) ^ N) : R) ^ 2 by
      rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val]]
  linear_combination
    -(↑(q ^ N) : R) * hsk -
      (↑(q ^ N) : R) * (↑((q⁻¹) ^ N) : R) ^ 2 * (∑ a : Fin N, jimboWeight q a) *
        jimboWeight_sum (N := N) q +
      (-figureEightBraid.jimboTrace (N := N) q -
        (((q : R) - ↑q⁻¹) ^ 2 - (↑((q⁻¹) ^ N) : R) ^ 2 +
          (↑(q ^ N) : R) * ↑((q⁻¹) ^ N) + 1) * (∑ a : Fin N, jimboWeight q a)) * ha

/-- Expanded Laurent form of the writhe-normalized Jimbo trace of `figureEightBraid`. -/
theorem jimboTrace_figureEightBraid_expanded (q : Rˣ) :
    figureEightBraid.jimboTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
        (↑(q ^ (2 * N)) + ↑((q⁻¹) ^ (2 * N)) - (q : R) ^ 2 + 1 - (↑q⁻¹ : R) ^ 2) := by
  rw [jimboTrace_figureEightBraid]
  linear_combination 2 * (∑ a : Fin N, jimboWeight q a) * Units.mul_inv q
end RingInvariants

section FieldInvariants
variable {K : Type*} [Field K] {N : ℕ}

/-- **Multiplicativity of the reduced $\mathfrak{sl}_N$ Jimbo trace under connected sum**. -/
@[simp]
theorem jimboReducedTrace_connectedSum (β₁ β₂ : MarkovBraid) (q : Kˣ) :
    (β₁.connectedSum β₂).jimboReducedTrace (N := N) q =
      β₁.jimboReducedTrace (N := N) q * β₂.jimboReducedTrace (N := N) q := by
  rw [jimboReducedTrace_def, jimboReducedTrace_def, jimboReducedTrace_def]
  by_cases hδ : (∑ a : Fin N, jimboWeight q a) = 0
  · rw [hδ]; simp
  · rw [div_mul_div_comm, ← sum_jimboWeight_mul_jimboTrace_connectedSum (N := N) β₁ β₂ q,
      mul_div_mul_left _ _ hδ]

/-- **Disjoint-union law for the reduced $\mathfrak{sl}_N$ Jimbo trace**. -/
@[simp]
theorem jimboReducedTrace_disjointUnion (β₁ β₂ : MarkovBraid) (q : Kˣ) :
    (β₁.disjointUnion β₂).jimboReducedTrace (N := N) q =
      (∑ a : Fin N, jimboWeight q a) *
        β₁.jimboReducedTrace (N := N) q * β₂.jimboReducedTrace (N := N) q := by
  rw [jimboReducedTrace_def, jimboReducedTrace_def, jimboReducedTrace_def, jimboTrace_disjointUnion]
  by_cases hδ : (∑ a : Fin N, jimboWeight q a) = 0
  · rw [hδ]; simp
  · rw [mul_div_cancel₀ _ hδ, mul_div_assoc]

/-- **Reduced closed-form $\mathfrak{sl}_N$ trace formula for two-strand torus braids**. -/
theorem add_inv_mul_jimboReducedTrace_twoStrand (q : Kˣ) (m : ℤ)
    (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    ((q : K) + ↑q⁻¹) * (twoStrand m).jimboReducedTrace (N := N) q =
      (↑q⁻¹ * (∑ a : Fin N, jimboWeight q a) + ↑(q ^ N)) * ↑((q ^ (1 - (N : ℤ))) ^ m) +
        ((q : K) * (∑ a : Fin N, jimboWeight q a) - ↑(q ^ N)) * ↑((-q ^ (-1 - (N : ℤ))) ^ m) := by
  apply mul_right_cancel₀ hδ
  rw [mul_assoc, jimboReducedTrace_mul_sum _ q hδ, add_inv_mul_jimboTrace_twoStrand]; ring

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `twoStrand 2` when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_twoStrand_two (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    (twoStrand 2).jimboReducedTrace (N := N) q =
      ↑((q⁻¹) ^ N) * ((q : K) - ↑q⁻¹) +
        (↑((q⁻¹) ^ N) : K) ^ 2 * (∑ a : Fin N, jimboWeight q a) := by
  apply mul_right_cancel₀ hδ
  rw [jimboReducedTrace_mul_sum _ q hδ, jimboTrace_twoStrand_two]; ring

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `twoStrand (-2)` when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_twoStrand_neg_two (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    (twoStrand (-2)).jimboReducedTrace (N := N) q =
      -↑(q ^ N) * ((q : K) - ↑q⁻¹) + (↑(q ^ N) : K) ^ 2 * (∑ a : Fin N, jimboWeight q a) := by
  apply mul_right_cancel₀ hδ
  rw [jimboReducedTrace_mul_sum _ q hδ, jimboTrace_twoStrand_neg_two]; ring

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `twoStrand 3` when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_twoStrand_three (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    (twoStrand 3).jimboReducedTrace (N := N) q =
      (↑((q⁻¹) ^ N) : K) ^ 2 * (((q : K) - ↑q⁻¹) ^ 2 + 2) - (↑((q⁻¹) ^ N) : K) ^ 4 := by
  rw [jimboReducedTrace_def, jimboTrace_twoStrand_three, mul_div_cancel_left₀ _ hδ]

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `twoStrand (-3)` when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_twoStrand_neg_three (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    (twoStrand (-3)).jimboReducedTrace (N := N) q =
      (↑(q ^ N) : K) ^ 2 * (((q : K) - ↑q⁻¹) ^ 2 + 2) - (↑(q ^ N) : K) ^ 4 := by
  rw [jimboReducedTrace_def, jimboTrace_twoStrand_neg_three, mul_div_cancel_left₀ _ hδ]

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `grannyKnot` over a field when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_grannyKnot (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    grannyKnot.jimboReducedTrace (N := N) q =
      ((↑((q⁻¹) ^ N) : K) ^ 2 * (((q : K) - ↑q⁻¹) ^ 2 + 2) - (↑((q⁻¹) ^ N) : K) ^ 4) ^ 2 := by
  rw [grannyKnot_def, jimboReducedTrace_connectedSum, jimboReducedTrace_twoStrand_three q hδ, ← sq]

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `squareKnot` over a field when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_squareKnot (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    squareKnot.jimboReducedTrace (N := N) q =
      ((↑((q⁻¹) ^ N) : K) ^ 2 * (((q : K) - ↑q⁻¹) ^ 2 + 2) - (↑((q⁻¹) ^ N) : K) ^ 4) *
        ((↑(q ^ N) : K) ^ 2 * (((q : K) - ↑q⁻¹) ^ 2 + 2) - (↑(q ^ N) : K) ^ 4) := by
  rw [squareKnot_def, jimboReducedTrace_connectedSum, jimboReducedTrace_twoStrand_three q hδ,
    jimboReducedTrace_twoStrand_neg_three q hδ]

/-- Reduced $\mathfrak{sl}_N$ Jimbo trace of `figureEightBraid` when $\delta_N(q) \neq 0$. -/
theorem jimboReducedTrace_figureEightBraid (q : Kˣ) (hδ : (∑ a : Fin N, jimboWeight q a) ≠ 0) :
    figureEightBraid.jimboReducedTrace (N := N) q =
      ↑(q ^ (2 * N)) + ↑((q⁻¹) ^ (2 * N)) - (q : K) ^ 2 + 1 - (↑q⁻¹ : K) ^ 2 := by
  rw [jimboReducedTrace_def, jimboTrace_figureEightBraid_expanded, mul_div_cancel_left₀ _ hδ]
end FieldInvariants

end PaperLib.MarkovBraid
