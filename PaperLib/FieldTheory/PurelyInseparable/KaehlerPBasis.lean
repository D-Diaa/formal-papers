/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.PurelyInseparable.ImperfectionDegree
public import PaperLib.FieldTheory.PurelyInseparable.LogDifferential

/-!
# Square-Zero Derivations and Matsumura's Differential $p$-Basis Theorem

This module develops square-zero derivation lifting and Matsumura's differential $p$-basis theory
for fields of prime characteristic $p$:

1. In the trivial square-zero extension $R \oplus R \varepsilon$ over a commutative ring $R$ of
   prime characteristic $p$, $(x + w \varepsilon)^p = x^p$. Over a field $K$ of prime
   characteristic $p$, lifting ring homomorphisms into $K \oplus K \varepsilon$ across simple
   purely inseparable extensions and Zorn's lemma yields separating $K^p$-derivations
   `PaperLib.Field.exists_derivation_eq_one_of_notMem` over any intermediate field
   $K^p \le E \le K$.
2. Cartier exactness ($0 \to K^p \to K \xrightarrow{d} \Omega^1_{K/K^p}$ and
   $0 \to K^p \to K \xrightarrow{d} \Omega^1_{K/\mathbb{F}_p}$), the differential span criterion
   for membership and generation over $K^p$, and Matsumura's equivalence between algebraic
   $p$-independence (respectively, tuple $p$-bases) of $b : \mathrm{Fin}\, n \to K$ and $K$-linear
   independence (respectively, canonical $K$-bases
   `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius` and
   `PaperLib.Field.IsTuplePBasis.kaehlerBasis`) of $(d b_i)_{i < n}$.
3. Unconditional $\mathbb{N}_\infty$-valued Kähler rank identities
   $\dim_K \Omega^1_{K/K^p} = \dim_K \Omega^1_{K/\mathbb{F}_p} = e(K)$, finite-dimensionality
   characterizations via `Field.ershovDegree`, Matsumura's exterior logarithmic differential bound
   `PaperLib.Field.imperfectionDegree_le_pow_of_forall_not_isDiffPIndependent`, and explicit
   evaluations on $\mathbb{F}_p$ and $\mathbb{F}_p(X)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius`: canonical $K$-basis
  $i \mapsto d_{K/K^p}(b_i)$ of $\Omega^1_{K/K^p}$ attached to a tuple $p$-basis
  $b : \mathrm{Fin}\, n \to K$.
- `PaperLib.Field.IsTuplePBasis.kaehlerBasis`: canonical $K$-basis
  $i \mapsto d_{K/\mathbb{F}_p}(b_i)$ of $\Omega^1_{K/\mathbb{F}_p}$ attached to a tuple
  $p$-basis $b : \mathrm{Fin}\, n \to K$.

## Main results

- `PaperLib.Field.trivSqZeroExt_pow_char`, `PaperLib.Field.exists_derivation_eq_one_of_notMem`:
  $p$-th powers in $R \oplus R \varepsilon$ and separating $K^p$-derivations $\delta : K \to K$
  vanishing on an intermediate field $E$ of $K / K^p$ with $\delta(y) = 1$ for $y \notin E$.
- `PaperLib.Field.kaehlerD_mem_of_mem_frobeniusAdjoin`,
  `PaperLib.Field.kaehlerD_mem_span_range_iff_mem_frobeniusAdjoin`,
  `PaperLib.Field.kaehlerD_zmod_mem_span_range_iff_mem_frobeniusAdjoin`,
  `PaperLib.Field.adjoin_frobeniusSubfield_eq_top_of_span_kaehlerD`,
  `PaperLib.Field.adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD`,
  `PaperLib.Field.adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD_zmod`,
  `PaperLib.Field.kaehlerD_frobeniusSubfield_eq_zero_iff`,
  `PaperLib.Field.kaehlerD_zmod_eq_zero_iff`: differential span characterizations of
  $K^p$-adjoining and Cartier exactness of $d_{K/K^p}$ and $d_{K/\mathbb{F}_p}$.
- `PaperLib.Field.linearIndependent_kaehlerD_frobenius_iff_isPIndependent`,
  `PaperLib.Field.linearIndependent_kaehlerD_zmod_iff_isPIndependent`,
  `PaperLib.Field.isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_frobenius`,
  `PaperLib.Field.isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_zmod`,
  `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius_apply`,
  `PaperLib.Field.IsTuplePBasis.kaehlerBasis_apply`,
  `PaperLib.Field.IsTuplePBasis.kaehlerBasis_map_kaehlerEquivFrobenius`,
  `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius_map_kaehlerEquivFrobenius_symm`: Matsumura's
  differential $p$-independence and $p$-basis equivalences and basis evaluations.
- `PaperLib.Field.finite_kaehlerDifferential_frobenius_of_isTuplePBasis`,
  `PaperLib.Field.finite_kaehlerDifferential_of_isTuplePBasis`,
  `PaperLib.Field.finrank_kaehlerDifferential_frobenius_eq_of_isTuplePBasis`,
  `PaperLib.Field.finrank_kaehlerDifferential_eq_of_isTuplePBasis`,
  `PaperLib.Field.rank_kaehlerDifferential_frobenius_toENat_eq_ershovDegree`,
  `PaperLib.Field.rank_kaehlerDifferential_toENat_eq_ershovDegree`,
  `PaperLib.Field.finite_kaehlerDifferential_frobenius_iff_ershovDegree_ne_top`,
  `PaperLib.Field.finite_kaehlerDifferential_iff_ershovDegree_ne_top`,
  `PaperLib.Field.ershovDegree_eq_finrank_kaehlerDifferential_frobenius`,
  `PaperLib.Field.ershovDegree_eq_finrank_kaehlerDifferential`,
  `PaperLib.Field.imperfectionDegree_le_pow_of_forall_not_isDiffPIndependent`: Kähler dimension
  identities with `Field.ershovDegree` and Matsumura's exterior differential bound on $[K : K^p]$.
- `PaperLib.Field.exists_derivation_X_eq_one_ratFunc_zmod`,
  `PaperLib.Field.finite_kaehlerDifferential_zmod`,
  `PaperLib.Field.finrank_kaehlerDifferential_zmod`,
  `PaperLib.Field.finite_kaehlerDifferential_ratFunc_zmod`,
  `PaperLib.Field.finrank_kaehlerDifferential_ratFunc_zmod`: concrete evaluations on $\mathbb{F}_p$
  and $\mathbb{F}_p(X)$.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch.
  9, §26, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. V,
  ISBN 3-540-19375-8, MR1080964.

## Tags

purely inseparable, p-basis, Kaehler differential, Cartier exactness, derivation, Ershov degree
-/

public section

open Field

namespace PaperLib.Field

section SquareZeroDerivation

/-- In the trivial square-zero extension $R \oplus R \varepsilon$ over a commutative ring $R$ of
prime characteristic $p$, the $p$-th power of $x + w \varepsilon$ equals $x^p + 0 \varepsilon$. -/
@[scoped grind =]
theorem trivSqZeroExt_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (x w : R) :
    (TrivSqZeroExt.inl x + TrivSqZeroExt.inr w : TrivSqZeroExt R R) ^ p =
      TrivSqZeroExt.inl (x ^ p) := by
  have : CharP (TrivSqZeroExt R R) p := ⟨fun n ↦ by
    rw [← map_natCast (TrivSqZeroExt.inlHom R R)]
    exact (TrivSqZeroExt.inl_injective (R := R) (M := R)).eq_iff.trans
      (CharP.cast_eq_zero_iff R p n)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  have hinr : (TrivSqZeroExt.inr w : TrivSqZeroExt R R) ^ p = 0 := by
    rw [hm, pow_add, sq, TrivSqZeroExt.inr_mul_inr, zero_mul]
  rw [add_pow_char, hinr, add_zero, TrivSqZeroExt.inl_pow]

private lemma trivSqZeroExt_fst_adjoin_simple {K : Type*} [_root_.Field K] (L : Subfield K) (z : K)
    (g : IntermediateField.adjoin L {z} →+* TrivSqZeroExt K K)
    (hfst : ∀ u : L, (g (algebraMap L _ u)).fst = (u : K))
    (hgz : (g (IntermediateField.AdjoinSimple.gen L z)).fst = z)
    (u : IntermediateField.adjoin L {z}) :
    (g u).fst = (u : K) := by
  rcases u with ⟨u, hu⟩
  induction hu using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hgz
  | algebraMap r => exact hfst r
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    exact (congrArg TrivSqZeroExt.fst (g.map_add ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)).trans
      (by rw [TrivSqZeroExt.fst_add, ih₁, ih₂])
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    exact (congrArg TrivSqZeroExt.fst (g.map_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)).trans
      (by rw [TrivSqZeroExt.fst_mul, ih₁, ih₂])
  | inv x₁ hx₁ ih =>
    by_cases hx0 : x₁ = 0
    · subst hx0
      simp only [inv_zero]
      exact (congrArg TrivSqZeroExt.fst g.map_zero).trans rfl
    · have hne : (⟨x₁, hx₁⟩ : IntermediateField.adjoin L {z}) ≠ 0 := Subtype.coe_ne_coe.mp hx0
      have h1 : (g ⟨x₁, hx₁⟩⁻¹).fst * x₁ = 1 := by
        have hfst_mul := congrArg TrivSqZeroExt.fst
          ((congrArg g (inv_mul_cancel₀ hne)).trans g.map_one)
        rwa [map_mul, TrivSqZeroExt.fst_mul, ih] at hfst_mul
      exact mul_right_cancel₀ hx0 (h1.trans (inv_mul_cancel₀ hx0).symm)

private lemma exists_trivSqZeroExt_step {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (L : Subfield K) (hFL : frobeniusSubfield K p ≤ L)
    (f : L →+* TrivSqZeroExt K K) (hfst : ∀ u : L, (f u).fst = (u : K))
    (hfF : ∀ (x : K) (hx : x ^ p ∈ L), f ⟨x ^ p, hx⟩ = TrivSqZeroExt.inl (x ^ p))
    {z : K} (hz : z ∉ L) (w : K) :
    ∃ (L' : Subfield K) (g : L' →+* TrivSqZeroExt K K),
      L ≤ L' ∧ ∃ hz' : z ∈ L', (∀ u : L', (g u).fst = (u : K)) ∧
        (∀ (u : K) (hu : u ∈ L) (hu' : u ∈ L'), g ⟨u, hu'⟩ = f ⟨u, hu⟩) ∧
        g ⟨z, hz'⟩ = TrivSqZeroExt.inl z + TrivSqZeroExt.inr w := by
  have hzp : z ^ p ∈ L := hFL (pow_mem_frobeniusSubfield z)
  let c : L := ⟨z ^ p, hzp⟩
  have hmonic : (Polynomial.X ^ p - Polynomial.C c).Monic :=
    Polynomial.monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
  have haeval : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C c) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, c]
    exact sub_self _
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C c) :=
    irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime) fun u hu ↦
      hz ((frobenius_inj K p (congrArg (algebraMap L K) hu)) ▸ u.2)
  have hmin : minpoly L z = Polynomial.X ^ p - Polynomial.C c :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  have heval : Polynomial.eval₂ f (TrivSqZeroExt.inl z + TrivSqZeroExt.inr w)
      (minpoly L z) = 0 := by
    rw [hmin, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      trivSqZeroExt_pow_char, hfF z hzp, sub_self]
  have hint : IsIntegral L z := ⟨_, hmonic, haeval⟩
  let M : IntermediateField L K := IntermediateField.adjoin L {z}
  let e := (IntermediateField.adjoinRootEquivAdjoin L hint).symm
  let g : M →+* TrivSqZeroExt K K :=
    (AdjoinRoot.lift f (TrivSqZeroExt.inl z + TrivSqZeroExt.inr w) heval).comp e.toRingHom
  have hgz : g (IntermediateField.AdjoinSimple.gen L z) =
      TrivSqZeroExt.inl z + TrivSqZeroExt.inr w := by
    have hroot : e (IntermediateField.AdjoinSimple.gen L z) = AdjoinRoot.root (minpoly L z) :=
      (IntermediateField.adjoinRootEquivAdjoin L hint).injective (by
        simp only [e, AlgEquiv.apply_symm_apply,
          IntermediateField.adjoinRootEquivAdjoin_apply_root])
    dsimp only [g, RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [hroot, AdjoinRoot.lift_root]
  have hg_base : ∀ u : L, g (algebraMap L M u) = f u := fun u ↦ by
    have hcomm : e (algebraMap L M u) = AdjoinRoot.of (minpoly L z) u := by
      rw [← AdjoinRoot.algebraMap_eq]
      exact e.commutes u
    dsimp only [g, RingHom.comp_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [hcomm, AdjoinRoot.lift_of]
  have hgfst : ∀ u : M, (g u).fst = (u : K) :=
    trivSqZeroExt_fst_adjoin_simple L z g
      (fun u ↦ (congrArg TrivSqZeroExt.fst (hg_base u)).trans (hfst u))
      ((congrArg TrivSqZeroExt.fst hgz).trans (by simp only [TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]))
  exact ⟨M.toSubfield, g, fun u hu ↦ M.algebraMap_mem ⟨u, hu⟩,
    IntermediateField.mem_adjoin_simple_self L z, hgfst, fun u hu _ ↦ hg_base ⟨u, hu⟩, hgz⟩

private lemma exists_trivSqZeroExt_lift_top {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (L₀ : Subfield K) (hFL₀ : frobeniusSubfield K p ≤ L₀)
    (f₀ : L₀ →+* TrivSqZeroExt K K) (hfst₀ : ∀ u : L₀, (f₀ u).fst = (u : K))
    (hf₀F : ∀ (x : K) (hx : x ^ p ∈ L₀), f₀ ⟨x ^ p, hx⟩ = TrivSqZeroExt.inl (x ^ p)) :
    ∃ fTop : K →+* TrivSqZeroExt K K, (∀ x : K, (fTop x).fst = x) ∧
      ∀ (x : K) (hx : x ∈ L₀), fTop x = f₀ ⟨x, hx⟩ := by
  -- Step 1: Apply Zorn's lemma to partial lifts over `L₀` using directed unions for chains.
  let Poset := { s : Σ L : Subfield K, L →+* TrivSqZeroExt K K //
    L₀ ≤ s.1 ∧ (∀ u : s.1, (s.2 u).fst = (u : K)) ∧
      ∀ (u : K) (hu₀ : u ∈ L₀) (hu : u ∈ s.1), s.2 ⟨u, hu⟩ = f₀ ⟨u, hu₀⟩ }
  let rel : Poset → Poset → Prop := fun s t ↦ s.1.1 ≤ t.1.1 ∧
    ∀ (u : K) (hs : u ∈ s.1.1) (ht : u ∈ t.1.1), t.1.2 ⟨u, ht⟩ = s.1.2 ⟨u, hs⟩
  obtain ⟨m, hm⟩ : ∃ m : Poset, ∀ a : Poset, rel m a → rel a m := by
    refine exists_maximal_of_chains_bounded (r := rel) (fun c hc ↦ ?_)
      fun {s₁ s₂ s₃} ⟨h12, he12⟩ ⟨h23, he23⟩ ↦
        ⟨h12.trans h23, fun u h1 h3 ↦ (he23 u (h12 h1) h3).trans (he12 u h1 (h12 h1))⟩
    have htot : ∀ {s₁ s₂ : Poset}, s₁ ∈ c → s₂ ∈ c → rel s₁ s₂ ∨ rel s₂ s₁ := by
      intro s₁ s₂ hs₁ hs₂
      by_cases h12 : s₁ = s₂
      · subst h12
        exact Or.inl ⟨le_rfl, fun _ _ _ ↦ rfl⟩
      · exact hc hs₁ hs₂ h12
    by_cases hc_empty : c = ∅
    · exact hc_empty ▸ ⟨⟨⟨L₀, f₀⟩, le_rfl, hfst₀, fun _ _ _ ↦ rfl⟩, fun _ ha ↦ False.elim ha⟩
    · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hc_empty
      have : Nonempty c := ⟨⟨s₀, hs₀⟩⟩
      have hdir : Directed (· ≤ ·) (fun s : c ↦ s.1.1.1) := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦
        (htot hs₁ hs₂).elim (fun h ↦ ⟨⟨s₂, hs₂⟩, h.1, le_rfl⟩) (fun h ↦ ⟨⟨s₁, hs₁⟩, le_rfl, h.1⟩)
      let Lub : Subfield K := ⨆ s : c, s.1.1.1
      have hmem : ∀ u : K, u ∈ Lub → ∃ s : c, u ∈ s.1.1.1 :=
        fun _ hu ↦ (Subfield.mem_iSup_of_directed hdir).mp hu
      let valFn : Lub → TrivSqZeroExt K K := fun u ↦
        (hmem u.1 u.2).choose.1.1.2 ⟨u.1, (hmem u.1 u.2).choose_spec⟩
      have hval : ∀ (s : c) (u : K) (hs : u ∈ s.1.1.1) (hub : u ∈ Lub),
          valFn ⟨u, hub⟩ = s.1.1.2 ⟨u, hs⟩ := fun s u hs hub ↦
        (htot (hmem u hub).choose.2 s.2).elim (fun h ↦ (h.2 u (hmem u hub).choose_spec hs).symm)
          fun h ↦ h.2 u hs (hmem u hub).choose_spec
      have hcom : ∀ x₁ x₂ : Lub, ∃ s : c, x₁.1 ∈ s.1.1.1 ∧ x₂.1 ∈ s.1.1.1 := fun x₁ x₂ ↦
        (htot (hmem x₁.1 x₁.2).choose.2 (hmem x₂.1 x₂.2).choose.2).elim
          (fun h ↦ ⟨_, h.1 (hmem x₁.1 x₁.2).choose_spec, (hmem x₂.1 x₂.2).choose_spec⟩)
          fun h ↦ ⟨_, (hmem x₁.1 x₁.2).choose_spec, h.1 (hmem x₂.1 x₂.2).choose_spec⟩
      let fub : Lub →+* TrivSqZeroExt K K :=
        { toFun := valFn
          map_one' := (hval ⟨s₀, hs₀⟩ 1 s₀.1.1.one_mem Lub.one_mem).trans s₀.1.2.map_one
          map_mul' := fun x₁ x₂ ↦ by
            rcases hcom x₁ x₂ with ⟨s, hs₁, hs₂⟩
            rw [hval s x₁.1 hs₁ x₁.2, hval s x₂.1 hs₂ x₂.2]
            exact (hval s _ (s.1.1.1.mul_mem hs₁ hs₂) (x₁ * x₂).2).trans
              (s.1.1.2.map_mul ⟨x₁.1, hs₁⟩ ⟨x₂.1, hs₂⟩)
          map_zero' := (hval ⟨s₀, hs₀⟩ 0 s₀.1.1.zero_mem Lub.zero_mem).trans s₀.1.2.map_zero
          map_add' := fun x₁ x₂ ↦ by
            rcases hcom x₁ x₂ with ⟨s, hs₁, hs₂⟩
            rw [hval s x₁.1 hs₁ x₁.2, hval s x₂.1 hs₂ x₂.2]
            exact (hval s _ (s.1.1.1.add_mem hs₁ hs₂) (x₁ + x₂).2).trans
              (s.1.1.2.map_add ⟨x₁.1, hs₁⟩ ⟨x₂.1, hs₂⟩) }
      refine ⟨⟨⟨Lub, fub⟩, s₀.2.1.trans (le_iSup (fun s : c ↦ s.1.1.1) ⟨s₀, hs₀⟩),
        fun ⟨u, hu⟩ ↦ ?_, fun u hu₀ hub ↦
          (hval ⟨s₀, hs₀⟩ u (s₀.2.1 hu₀) hub).trans (s₀.2.2.2 u hu₀ (s₀.2.1 hu₀))⟩,
        fun s hs ↦ ⟨le_iSup (fun t : c ↦ t.1.1.1) ⟨s, hs⟩, fun u hsu hub ↦ hval ⟨s, hs⟩ u hsu hub⟩⟩
      rcases hmem u hu with ⟨⟨s, hs⟩, hsu⟩
      exact (congrArg TrivSqZeroExt.fst (hval ⟨s, hs⟩ u hsu hu)).trans (s.2.2.1 ⟨u, hsu⟩)
  -- Step 2: Maximal extension covers all of `K`, since any missing element extends via `0`.
  have hm_top : m.1.1 = ⊤ := by
    ext z
    simp only [Subfield.mem_top, iff_true]
    by_contra hz
    have hmF : ∀ (x : K) (hx : x ^ p ∈ m.1.1), m.1.2 ⟨x ^ p, hx⟩ = TrivSqZeroExt.inl (x ^ p) :=
      fun x hx ↦
        (m.2.2.2 (x ^ p) (hFL₀ (pow_mem_frobeniusSubfield x)) hx).trans
          (hf₀F x (hFL₀ (pow_mem_frobeniusSubfield x)))
    obtain ⟨L', g, hle', hz', hgfst, hg_base, _⟩ :=
      exists_trivSqZeroExt_step p m.1.1 (hFL₀.trans m.2.1) m.1.2 m.2.2.1 hmF hz 0
    exact hz ((hm ⟨⟨L', g⟩, m.2.1.trans hle', hgfst,
      fun u hu₀ hu' ↦ (hg_base u (m.2.1 hu₀) hu').trans (m.2.2.2 u hu₀ (m.2.1 hu₀))⟩
      ⟨hle', hg_base⟩).1 hz')
  -- Step 3: Package the maximal lift as a global ring homomorphism `K →+* TrivSqZeroExt K K`.
  have hmem_m : ∀ x : K, x ∈ m.1.1 := fun x ↦ hm_top ▸ Subfield.mem_top x
  refine ⟨{ toFun := fun x ↦ m.1.2 ⟨x, hmem_m x⟩
            map_one' := m.1.2.map_one
            map_mul' := fun x₁ x₂ ↦ m.1.2.map_mul ⟨x₁, hmem_m x₁⟩ ⟨x₂, hmem_m x₂⟩
            map_zero' := m.1.2.map_zero
            map_add' := fun x₁ x₂ ↦ m.1.2.map_add ⟨x₁, hmem_m x₁⟩ ⟨x₂, hmem_m x₂⟩ },
    fun x ↦ m.2.2.1 ⟨x, hmem_m x⟩, fun x hx ↦ m.2.2.2 x hx (hmem_m x)⟩

/-- Over a field $K$ of prime characteristic $p$, for any intermediate field $E$ over
`Field.frobeniusSubfield K p` and any $y \in K \setminus E$, there exists a $K^p$-derivation
$\delta : K \to K$ vanishing on $E$ with $\delta(y) = 1$. -/
theorem exists_derivation_eq_one_of_notMem {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [ExpChar K p] (E : IntermediateField (frobeniusSubfield K p) K) {y : K} (hy : y ∉ E) :
    ∃ δ : Derivation (frobeniusSubfield K p) K K, (∀ x ∈ E, δ x = 0) ∧ δ y = 1 := by
  have : CharP K p := (expChar_prime_iff K Fact.out).mp ‹_›
  let F : Subfield K := frobeniusSubfield K p
  have hFE : F ≤ E.toSubfield := fun x hx ↦ E.algebraMap_mem ⟨x, hx⟩
  let fE : E.toSubfield →+* TrivSqZeroExt K K :=
    (TrivSqZeroExt.inlHom K K).comp E.toSubfield.subtype
  have hy' : y ∉ E.toSubfield := hy
  obtain ⟨L₀, f₀, hEL₀, hy₀, hfst₀, hf₀_base, hfy₀⟩ :=
    exists_trivSqZeroExt_step p E.toSubfield hFE fE (fun _ ↦ rfl) (fun _ _ ↦ rfl) hy' 1
  have hf₀F : ∀ (x : K) (hx : x ^ p ∈ L₀), f₀ ⟨x ^ p, hx⟩ = TrivSqZeroExt.inl (x ^ p) :=
    fun x hx ↦ hf₀_base (x ^ p) (hFE (pow_mem_frobeniusSubfield x)) hx
  obtain ⟨fTop, hfTop_fst, hfTop_L₀⟩ :=
    exists_trivSqZeroExt_lift_top p L₀ (hFE.trans hEL₀) f₀ hfst₀ hf₀F
  have hfTop_E : ∀ x ∈ E, fTop x = TrivSqZeroExt.inl x := fun x hxE ↦
    (hfTop_L₀ x (hEL₀ hxE)).trans (hf₀_base x hxE (hEL₀ hxE))
  refine ⟨{ toFun := fun x ↦ (fTop x).snd
            map_add' := fun x₁ x₂ ↦
              (congrArg TrivSqZeroExt.snd (fTop.map_add x₁ x₂)).trans (TrivSqZeroExt.snd_add _ _)
            map_smul' := fun r x ↦ by
              have hmul := congrArg TrivSqZeroExt.snd (fTop.map_mul r.1 x)
              rw [TrivSqZeroExt.snd_mul, hfTop_E r.1 (hFE r.2), TrivSqZeroExt.fst_inl,
                TrivSqZeroExt.snd_inl, smul_zero, add_zero, smul_eq_mul] at hmul
              simpa only [Subfield.smul_def, smul_eq_mul, RingHom.id_apply] using hmul
            map_one_eq_zero' :=
              (congrArg TrivSqZeroExt.snd fTop.map_one).trans TrivSqZeroExt.snd_one
            leibniz' := fun x₁ x₂ ↦ by
              have hmul := congrArg TrivSqZeroExt.snd (fTop.map_mul x₁ x₂)
              rw [TrivSqZeroExt.snd_mul, hfTop_fst x₁, hfTop_fst x₂, op_smul_eq_smul,
                smul_eq_mul, smul_eq_mul] at hmul
              rw [smul_eq_mul, smul_eq_mul]
              exact hmul },
    fun x hxE ↦ (congrArg TrivSqZeroExt.snd (hfTop_E x hxE)).trans (TrivSqZeroExt.snd_inl K x),
    (congrArg TrivSqZeroExt.snd ((hfTop_L₀ y hy₀).trans hfy₀)).trans (by
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add])⟩

end SquareZeroDerivation

section MatsumuraEquivalence

/-- Over a field $K$ of exponential characteristic $p$, if the Kähler differentials of a subset
$s \subseteq K$ lie in a $K$-submodule $W \le \Omega^1_{K/K^p}$, then the Kähler differential of
every element of $K^p(s)$ lies in $W$. -/
theorem kaehlerD_mem_of_mem_frobeniusAdjoin {K : Type*} [_root_.Field K] (p : ℕ) [ExpChar K p]
    {W : Submodule K Ω[K⁄frobeniusSubfield K p]} {s : Set K}
    (hs : ∀ z ∈ s, KaehlerDifferential.D (frobeniusSubfield K p) K z ∈ W)
    {x : K} (hx : x ∈ frobeniusAdjoin K p s) :
    KaehlerDifferential.D (frobeniusSubfield K p) K x ∈ W := by
  rw [← IntermediateField.mem_toSubalgebra, frobeniusAdjoin_toSubalgebra] at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact W.zero_mem
  | add _ _ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact W.add_mem ih₁ ih₂
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    rw [Derivation.leibniz]
    exact W.add_mem (W.smul_mem x₁ ih₂) (W.smul_mem x₂ ih₁)

/-- Over a field $K$ of prime characteristic $p$, $d_{K/K^p}(a)$ lies in the $K$-span of
$\{d_{K/K^p}(b_i)\}_{i \in \iota}$ if and only if $a \in K^p(\{b_i\}_{i \in \iota})$. -/
theorem kaehlerD_mem_span_range_iff_mem_frobeniusAdjoin {K : Type*} [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [ExpChar K p] {ι : Type*} (b : ι → K) (a : K) :
    KaehlerDifferential.D (frobeniusSubfield K p) K a ∈
      Submodule.span K
        (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) ↔
      a ∈ frobeniusAdjoin K p (Set.range b) := by
  refine ⟨fun hmem ↦ ?_, kaehlerD_mem_of_mem_frobeniusAdjoin p fun z hz ↦ by
    rcases hz with ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩⟩
  by_contra ha
  obtain ⟨δ, hδE, hδa⟩ :=
    exists_derivation_eq_one_of_notMem p (frobeniusAdjoin K p (Set.range b)) ha
  have hle : Submodule.span K
      (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) ≤
      LinearMap.ker δ.liftKaehlerDifferential := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
    refine hδE (b i) ?_
    rw [← IntermediateField.mem_toSubalgebra, frobeniusAdjoin_toSubalgebra]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hδa0 : δ a = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D]
    exact hle hmem
  exact one_ne_zero (hδa.symm.trans hδa0)

private lemma map_span_kaehlerD_zmod {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] {ι : Type*} (b : ι → K) :
    Submodule.map (kaehlerEquivFrobenius K p).toLinearMap
        (Submodule.span K (Set.range fun i ↦ KaehlerDifferential.D (ZMod p) K (b i))) =
      Submodule.span K
        (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) := by
  have hcomp :
      (kaehlerEquivFrobenius K p).toLinearMap ∘
          (fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) =
        fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i) :=
    funext fun i ↦ kaehlerEquivFrobenius_D K p (b i)
  rw [Submodule.map_span, ← Set.range_comp, hcomp]

/-- Over a field $K$ of prime characteristic $p$, $d_{K/\mathbb{F}_p}(a)$ lies in the $K$-span of
$\{d_{K/\mathbb{F}_p}(b_i)\}_{i \in \iota}$ if and only if $a \in K^p(\{b_i\}_{i \in \iota})$. -/
theorem kaehlerD_zmod_mem_span_range_iff_mem_frobeniusAdjoin {K : Type*} [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {ι : Type*} (b : ι → K) (a : K) :
    KaehlerDifferential.D (ZMod p) K a ∈
      Submodule.span K (Set.range fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) ↔
      a ∈ frobeniusAdjoin K p (Set.range b) := by
  rw [← kaehlerD_mem_span_range_iff_mem_frobeniusAdjoin p b a, ← kaehlerEquivFrobenius_D K p a,
    ← map_span_kaehlerD_zmod p b]
  exact ⟨fun h ↦ Submodule.mem_map_of_mem h, fun h ↦ by
    rcases Submodule.mem_map.mp h with ⟨ω, hω, hω_eq⟩
    exact (kaehlerEquivFrobenius K p).injective hω_eq ▸ hω⟩

/-- Matsumura's differential spanning property: over a field $K$ of prime characteristic $p$, if
the Kähler differentials $\{d_{K/K^p}(b_i)\}_{i \in \iota}$ span $\Omega^1_{K/K^p}$ over $K$, then
adjoining $\{b_i\}_{i \in \iota}$ to `Field.frobeniusSubfield K p` exhausts $K$. -/
theorem adjoin_frobeniusSubfield_eq_top_of_span_kaehlerD {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] {ι : Type*} (b : ι → K)
    (hspan : Submodule.span K
      (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) = ⊤) :
    frobeniusAdjoin K p (Set.range b) = ⊤ := by
  ext a
  simp only [IntermediateField.mem_top,
    ← kaehlerD_mem_span_range_iff_mem_frobeniusAdjoin p b a, hspan, Submodule.mem_top]

/-- Over a field $K$ of prime characteristic $p$, adjoining $\{b_i\}_{i \in \iota}$ to $K^p$
exhausts $K$ if and only if $\{d_{K/K^p}(b_i)\}_{i \in \iota}$ spans $\Omega^1_{K/K^p}$ over
$K$. -/
theorem adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] {ι : Type*} (b : ι → K) :
    frobeniusAdjoin K p (Set.range b) = ⊤ ↔
      Submodule.span K
        (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) = ⊤ := by
  refine ⟨fun htop ↦ ?_, adjoin_frobeniusSubfield_eq_top_of_span_kaehlerD p b⟩
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ frobeniusAdjoin K p (Set.range b) := htop ▸ trivial
  exact kaehlerD_mem_of_mem_frobeniusAdjoin p
    (fun z hz ↦ by rcases hz with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩) hx

/-- Over a field $K$ of prime characteristic $p$, adjoining $\{b_i\}_{i \in \iota}$ to $K^p$
exhausts $K$ if and only if $\{d_{K/\mathbb{F}_p}(b_i)\}_{i \in \iota}$ spans
$\Omega^1_{K/\mathbb{F}_p}$ over $K$. -/
theorem adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD_zmod {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {ι : Type*} (b : ι → K) :
    frobeniusAdjoin K p (Set.range b) = ⊤ ↔
      Submodule.span K (Set.range fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) = ⊤ := by
  rw [adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD p b, ← map_span_kaehlerD_zmod p b]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Submodule.map_injective_of_injective (kaehlerEquivFrobenius K p).injective ?_
    rw [h, Submodule.map_top, LinearEquiv.range]
  · rw [h, Submodule.map_top, LinearEquiv.range]

/-- Cartier exactness of $0 \to K^p \to K \xrightarrow{d} \Omega^1_{K/K^p}$ in prime characteristic
$p$: $d_{K/K^p}(x) = 0$ if and only if $x \in K^p$. -/
@[simp, grind =_]
theorem kaehlerD_frobeniusSubfield_eq_zero_iff {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [ExpChar K p] (x : K) :
    KaehlerDifferential.D (frobeniusSubfield K p) K x = 0 ↔ x ∈ frobeniusSubfield K p := by
  have : CharP K p := (expChar_prime_iff K Fact.out).mp ‹_›
  refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    have hx' : x ∉ (⊥ : IntermediateField (frobeniusSubfield K p) K) := by
      rw [IntermediateField.mem_bot]
      rintro ⟨r, rfl⟩
      exact hx r.2
    obtain ⟨δ, _, hδx⟩ := exists_derivation_eq_one_of_notMem p ⊥ hx'
    have hzero : δ x = 0 := by
      rw [← Derivation.liftKaehlerDifferential_comp_D, h0, map_zero]
    exact one_ne_zero (hδx.symm.trans hzero)
  · obtain ⟨y, rfl⟩ := (mem_frobeniusSubfield_iff (p := p)).mp hx
    exact kaehlerD_pow_char_eq_zero p y

/-- Cartier exactness of $0 \to K^p \to K \xrightarrow{d} \Omega^1_{K/\mathbb{F}_p}$ in prime
characteristic $p$: $d_{K/\mathbb{F}_p}(x) = 0$ if and only if $x \in K^p$. -/
@[scoped simp, scoped grind =]
theorem kaehlerD_zmod_eq_zero_iff {K : Type*} [_root_.Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (x : K) :
    KaehlerDifferential.D (ZMod p) K x = 0 ↔ x ∈ frobeniusSubfield K p := by
  rw [← (kaehlerEquivFrobenius K p).map_eq_zero_iff, kaehlerEquivFrobenius_D,
    kaehlerD_frobeniusSubfield_eq_zero_iff p x]

/-- Matsumura's differential $p$-independence equivalence over $K^p$: for an $n$-tuple
$b : \mathrm{Fin}\, n \to K$ in prime characteristic $p$, the differentials $d_{K/K^p}(b_i)$ are
$K$-linearly independent in $\Omega^1_{K/K^p}$ if and only if $b$ is $p$-independent in $K$. -/
theorem linearIndependent_kaehlerD_frobenius_iff_isPIndependent {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] {n : ℕ} (b : Fin n → K) :
    LinearIndependent K (fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) ↔
      IsPIndependent K p b := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ isPIndependent_empty b, fun _ ↦ linearIndependent_empty_type⟩
  | succ m ih =>
    conv_lhs => rw [← Fin.snoc_init_self b]
    conv_rhs => rw [← Fin.snoc_init_self b]
    have hcomp :
        (fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K
          (Fin.snoc (Fin.init b) (b (Fin.last m)) i)) =
        Fin.snoc (fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (Fin.init b i))
          (KaehlerDifferential.D (frobeniusSubfield K p) K (b (Fin.last m))) := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
      · intro i
        simp only [Fin.snoc_castSucc]
    rw [hcomp, linearIndependent_finSnoc, isPIndependent_snoc_iff, ih (Fin.init b),
      kaehlerD_mem_span_range_iff_mem_frobeniusAdjoin p (Fin.init b) (b (Fin.last m))]

/-- Matsumura's differential $p$-independence equivalence over $\mathbb{F}_p$: for an $n$-tuple
$b : \mathrm{Fin}\, n \to K$ in prime characteristic $p$, the differentials
$d_{K/\mathbb{F}_p}(b_i)$ are $K$-linearly independent in $\Omega^1_{K/\mathbb{F}_p}$ if and only
if $b$ is $p$-independent in $K$. -/
theorem linearIndependent_kaehlerD_zmod_iff_isPIndependent {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {n : ℕ} (b : Fin n → K) :
    LinearIndependent K (fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) ↔
      IsPIndependent K p b := by
  rw [← linearIndependent_kaehlerD_frobenius_iff_isPIndependent p b]
  have hcomp : (fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) =
      (kaehlerEquivFrobenius K p).toLinearMap ∘
        (fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) :=
    funext fun i ↦ (kaehlerEquivFrobenius_D K p (b i)).symm
  rw [hcomp]
  exact (LinearMap.linearIndependent_iff (kaehlerEquivFrobenius K p).toLinearMap
    (LinearEquiv.ker (kaehlerEquivFrobenius K p))).symm

/-- Matsumura's $p$-basis theorem over $K^p$: an $n$-tuple $b : \mathrm{Fin}\, n \to K$ in a field
$K$ of prime characteristic $p$ is a tuple $p$-basis of $K$ if and only if $d_{K/K^p}(b_i)$ is a
$K$-linearly independent spanning family in $\Omega^1_{K/K^p}$. -/
theorem isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_frobenius {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] {n : ℕ} (b : Fin n → K) :
    IsTuplePBasis K p b ↔
      LinearIndependent K (fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) ∧
        Submodule.span K
          (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) = ⊤ := by
  rw [isTuplePBasis_iff, linearIndependent_kaehlerD_frobenius_iff_isPIndependent p b,
    adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD p b]

/-- Matsumura's $p$-basis theorem over $\mathbb{F}_p$: an $n$-tuple $b : \mathrm{Fin}\, n \to K$ in
a field $K$ of prime characteristic $p$ is a tuple $p$-basis of $K$ if and only if
$d_{K/\mathbb{F}_p}(b_i)$ is a $K$-linearly independent spanning family in
$\Omega^1_{K/\mathbb{F}_p}$. -/
theorem isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_zmod {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {n : ℕ} (b : Fin n → K) :
    IsTuplePBasis K p b ↔
      LinearIndependent K (fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) ∧
        Submodule.span K (Set.range fun i ↦ KaehlerDifferential.D (ZMod p) K (b i)) = ⊤ := by
  rw [isTuplePBasis_iff, linearIndependent_kaehlerD_zmod_iff_isPIndependent p b,
    adjoin_frobeniusSubfield_eq_top_iff_span_kaehlerD_zmod p b]

/-- Canonical $K$-basis $i \mapsto d_{K/K^p}(b_i)$ of $\Omega^1_{K/K^p}$ attached to a tuple
$p$-basis $b : \mathrm{Fin}\, n \to K$ in prime characteristic $p$. -/
noncomputable def IsTuplePBasis.kaehlerBasisFrobenius {K : Type*} [_root_.Field K] {p n : ℕ}
    [Fact p.Prime] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) :
    Module.Basis (Fin n) K Ω[K⁄frobeniusSubfield K p] :=
  Module.Basis.mk
    (((isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_frobenius p b).mp hb).1)
    (((isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_frobenius p b).mp hb).2.ge)

/-- Evaluation of `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius` at $i \in \mathrm{Fin}\, n$
equals $d_{K/K^p}(b_i)$. -/
@[simp, grind =]
theorem IsTuplePBasis.kaehlerBasisFrobenius_apply {K : Type*} [_root_.Field K] {p n : ℕ}
    [Fact p.Prime] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) (i : Fin n) :
    IsTuplePBasis.kaehlerBasisFrobenius hb i =
      KaehlerDifferential.D (frobeniusSubfield K p) K (b i) :=
  Module.Basis.mk_apply _ _ i

/-- Canonical $K$-basis $i \mapsto d_{K/\mathbb{F}_p}(b_i)$ of $\Omega^1_{K/\mathbb{F}_p}$
attached to a tuple $p$-basis $b : \mathrm{Fin}\, n \to K$ in prime characteristic $p$. -/
noncomputable def IsTuplePBasis.kaehlerBasis {K : Type*} [_root_.Field K] {p n : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) :
    Module.Basis (Fin n) K Ω[K⁄ZMod p] :=
  Module.Basis.mk
    (((isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_zmod p b).mp hb).1)
    (((isTuplePBasis_iff_linearIndependent_and_span_kaehlerD_zmod p b).mp hb).2.ge)

/-- Evaluation of `PaperLib.Field.IsTuplePBasis.kaehlerBasis` at $i \in \mathrm{Fin}\, n$ equals
$d_{K/\mathbb{F}_p}(b_i)$. -/
@[simp, grind =]
theorem IsTuplePBasis.kaehlerBasis_apply {K : Type*} [_root_.Field K] {p n : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) (i : Fin n) :
    IsTuplePBasis.kaehlerBasis hb i = KaehlerDifferential.D (ZMod p) K (b i) :=
  Module.Basis.mk_apply _ _ i

/-- Mapping `PaperLib.Field.IsTuplePBasis.kaehlerBasis` across `Field.kaehlerEquivFrobenius` yields
`PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius`. -/
@[simp]
theorem IsTuplePBasis.kaehlerBasis_map_kaehlerEquivFrobenius {K : Type*} [_root_.Field K] {p n : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K}
    (hb : IsTuplePBasis K p b) :
    (IsTuplePBasis.kaehlerBasis hb).map (kaehlerEquivFrobenius K p) =
      IsTuplePBasis.kaehlerBasisFrobenius hb := by
  ext i
  simp only [Module.Basis.map_apply, kaehlerBasis_apply, kaehlerEquivFrobenius_D,
    kaehlerBasisFrobenius_apply]

/-- Mapping `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius` across
`(Field.kaehlerEquivFrobenius K p).symm` yields `PaperLib.Field.IsTuplePBasis.kaehlerBasis`. -/
@[simp]
theorem IsTuplePBasis.kaehlerBasisFrobenius_map_kaehlerEquivFrobenius_symm {K : Type*}
    [_root_.Field K] {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K}
    (hb : IsTuplePBasis K p b) :
    (IsTuplePBasis.kaehlerBasisFrobenius hb).map (kaehlerEquivFrobenius K p).symm =
      IsTuplePBasis.kaehlerBasis hb := by
  ext i
  simp only [Module.Basis.map_apply, kaehlerBasisFrobenius_apply, kaehlerEquivFrobenius_symm_D,
    kaehlerBasis_apply]

/-- If $b : \mathrm{Fin}\, n \to K$ is a tuple $p$-basis of $K$ in prime characteristic $p$, then
$\Omega^1_{K/K^p}$ is finite-dimensional over $K$. -/
theorem finite_kaehlerDifferential_frobenius_of_isTuplePBasis {K : Type*} [_root_.Field K]
    {p n : ℕ} [Fact p.Prime] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) :
    Module.Finite K Ω[K⁄frobeniusSubfield K p] :=
  Module.Finite.of_basis (IsTuplePBasis.kaehlerBasisFrobenius hb)

/-- If $b : \mathrm{Fin}\, n \to K$ is a tuple $p$-basis of $K$ in prime characteristic $p$, then
$\Omega^1_{K/\mathbb{F}_p}$ is finite-dimensional over $K$. -/
theorem finite_kaehlerDifferential_of_isTuplePBasis {K : Type*} [_root_.Field K] {p n : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K}
    (hb : IsTuplePBasis K p b) :
    Module.Finite K Ω[K⁄ZMod p] :=
  Module.Finite.of_basis (IsTuplePBasis.kaehlerBasis hb)

/-- If $b : \mathrm{Fin}\, n \to K$ is a tuple $p$-basis of $K$ in prime characteristic $p$, then
$\dim_K \Omega^1_{K/K^p} = n$ (where `PaperLib.Field.IsTuplePBasis.kaehlerBasisFrobenius`
witnesses both `Module.Free` and `Module.Finite` over $K$). -/
theorem finrank_kaehlerDifferential_frobenius_eq_of_isTuplePBasis {K : Type*} [_root_.Field K]
    {p n : ℕ} [Fact p.Prime] [ExpChar K p] {b : Fin n → K} (hb : IsTuplePBasis K p b) :
    Module.finrank K Ω[K⁄frobeniusSubfield K p] = n := by
  rw [Module.finrank_eq_card_basis (IsTuplePBasis.kaehlerBasisFrobenius hb), Fintype.card_fin]

/-- If $b : \mathrm{Fin}\, n \to K$ is a tuple $p$-basis of $K$ in prime characteristic $p$, then
$\dim_K \Omega^1_{K/\mathbb{F}_p} = n$ (where `PaperLib.Field.IsTuplePBasis.kaehlerBasis`
witnesses both `Module.Free` and `Module.Finite` over $K$). -/
theorem finrank_kaehlerDifferential_eq_of_isTuplePBasis {K : Type*} [_root_.Field K] {p n : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] {b : Fin n → K}
    (hb : IsTuplePBasis K p b) :
    Module.finrank K Ω[K⁄ZMod p] = n := by
  rw [Module.finrank_eq_card_basis (IsTuplePBasis.kaehlerBasis hb), Fintype.card_fin]

/-- Unconditional Kähler rank identity over $K^p$ in prime characteristic $p$: the
$\mathbb{N}_\infty$-valued $K$-dimension of $\Omega^1_{K/K^p}$ equals the Ershov degree
`Field.ershovDegree K p`. -/
theorem rank_kaehlerDifferential_frobenius_toENat_eq_ershovDegree (K : Type*) [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] :
    Cardinal.toENat (Module.rank K Ω[K⁄frobeniusSubfield K p]) = ershovDegree K p := by
  cases h : ershovDegree K p with
  | coe e =>
    obtain ⟨b, hb⟩ := (ershovDegree_eq_coe_iff e).mp h
    have : Module.Finite K Ω[K⁄frobeniusSubfield K p] :=
      finite_kaehlerDifferential_frobenius_of_isTuplePBasis hb
    rw [← Module.finrank_eq_rank, finrank_kaehlerDifferential_frobenius_eq_of_isTuplePBasis hb,
      map_natCast]
  | top =>
    by_contra hne
    cases hr : Cardinal.toENat (Module.rank K Ω[K⁄frobeniusSubfield K p]) with
    | top => exact hne hr
    | coe m =>
      have hle : Module.rank K Ω[K⁄frobeniusSubfield K p] ≤ (m : Cardinal) :=
        Cardinal.toENat_le_natCast.mp hr.le
      obtain ⟨b, hb⟩ := (ershovDegree_eq_top_iff.mp h) (m + 1)
      have hli := (linearIndependent_kaehlerD_frobenius_iff_isPIndependent p b).mpr hb
      have hcard : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank K Ω[K⁄frobeniusSubfield K p] := by
        simpa using (hli.comp ULift.down ULift.down_injective).cardinal_le_rank
      have hbad : m + 1 ≤ m := Nat.cast_le.mp (hcard.trans hle)
      omega

/-- Unconditional Kähler rank identity over $\mathbb{F}_p$ in prime characteristic $p$: the
$\mathbb{N}_\infty$-valued $K$-dimension of $\Omega^1_{K/\mathbb{F}_p}$ equals the Ershov degree
`Field.ershovDegree K p`. -/
theorem rank_kaehlerDifferential_toENat_eq_ershovDegree (K : Type*) [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] :
    Cardinal.toENat (Module.rank K Ω[K⁄ZMod p]) = ershovDegree K p := by
  rw [(kaehlerEquivFrobenius K p).rank_eq,
    rank_kaehlerDifferential_frobenius_toENat_eq_ershovDegree K p]

/-- In prime characteristic $p$, $\Omega^1_{K/K^p}$ is finite-dimensional over $K$ if and only if
the Ershov degree `Field.ershovDegree K p` is finite. -/
theorem finite_kaehlerDifferential_frobenius_iff_ershovDegree_ne_top (K : Type*) [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] :
    Module.Finite K Ω[K⁄frobeniusSubfield K p] ↔ ershovDegree K p ≠ ⊤ := by
  refine ⟨fun hfin htop ↦ ?_, fun hne ↦ ?_⟩
  · have hr := rank_kaehlerDifferential_frobenius_toENat_eq_ershovDegree K p
    rw [← Module.finrank_eq_rank, map_natCast, htop] at hr
    exact WithTop.coe_ne_top hr
  · cases h : ershovDegree K p with
    | top => exact False.elim (hne h)
    | coe e =>
      obtain ⟨b, hb⟩ := (ershovDegree_eq_coe_iff e).mp h
      exact finite_kaehlerDifferential_frobenius_of_isTuplePBasis hb

/-- In prime characteristic $p$, $\Omega^1_{K/\mathbb{F}_p}$ is finite-dimensional over $K$ if and
only if the Ershov degree `Field.ershovDegree K p` is finite. -/
theorem finite_kaehlerDifferential_iff_ershovDegree_ne_top (K : Type*) [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] :
    Module.Finite K Ω[K⁄ZMod p] ↔ ershovDegree K p ≠ ⊤ := by
  rw [Module.Finite.equiv_iff (kaehlerEquivFrobenius K p),
    finite_kaehlerDifferential_frobenius_iff_ershovDegree_ne_top K p]

/-- When $\Omega^1_{K/K^p}$ is finite-dimensional over $K$ in prime characteristic $p$ (with
`Module.Free` automatic over the field $K$), the Ershov degree `Field.ershovDegree K p` equals
$\dim_K \Omega^1_{K/K^p}$. -/
theorem ershovDegree_eq_finrank_kaehlerDifferential_frobenius (K : Type*) [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [ExpChar K p] [Module.Finite K Ω[K⁄frobeniusSubfield K p]] :
    ershovDegree K p = (Module.finrank K Ω[K⁄frobeniusSubfield K p] : ℕ∞) := by
  rw [← rank_kaehlerDifferential_frobenius_toENat_eq_ershovDegree K p, ← Module.finrank_eq_rank,
    map_natCast]

/-- When $\Omega^1_{K/\mathbb{F}_p}$ is finite-dimensional over $K$ in prime characteristic $p$
(with `Module.Free` automatic over the field $K$), the Ershov degree `Field.ershovDegree K p`
equals $\dim_K \Omega^1_{K/\mathbb{F}_p}$. -/
theorem ershovDegree_eq_finrank_kaehlerDifferential (K : Type*) [_root_.Field K] (p : ℕ)
    [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p] [Module.Finite K Ω[K⁄ZMod p]] :
    ershovDegree K p = (Module.finrank K Ω[K⁄ZMod p] : ℕ∞) := by
  rw [← rank_kaehlerDifferential_toENat_eq_ershovDegree K p, ← Module.finrank_eq_rank, map_natCast]

/-- Matsumura's unconditional exterior differential degree bound: over a field $K$ of prime
characteristic $p$, if no $(q + 1)$-tuple of units in $K$ satisfies `Field.IsDiffPIndependent`,
then $[K : K^p] \le p^q$. -/
theorem imperfectionDegree_le_pow_of_forall_not_isDiffPIndependent {K : Type*} [_root_.Field K]
    (p : ℕ) [Fact p.Prime] [ExpChar K p] (q : ℕ)
    (h : ∀ x : Fin (q + 1) → Kˣ, ¬ IsDiffPIndependent K p (q + 1) x) :
    HasImperfectionDegreeAtMost K p q := by
  -- Step 1: Extract a maximal `K`-linearly independent subset `s` of logarithmic differentials.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range (kaehlerDlog K p))
  have hmem : ∀ ω : s, ∃ u : Kˣ, kaehlerDlog K p u = ω.1 := fun ω ↦ hs_sub ω.2
  let uFn : s → Kˣ := fun ω ↦ (hmem ω).choose
  have huFn : ∀ ω : s, kaehlerDlog K p (uFn ω) = ω.1 := fun ω ↦ (hmem ω).choose_spec
  -- Step 2: Deduce `Finite s` and `Fintype.card s ≤ q` from the absence of `(q+1)`-independent
  -- unit tuples.
  have hno_emb : ¬ Nonempty (Fin (q + 1) ↪ s) := by
    rintro ⟨emb⟩
    refine h (fun i ↦ uFn (emb i)) ?_
    rw [isDiffPIndependent_iff_linearIndependent]
    have hcomp : (fun i : Fin (q + 1) ↦ kaehlerDlog K p (uFn (emb i))) = Subtype.val ∘ emb :=
      funext fun i ↦ huFn (emb i)
    rw [hcomp]
    exact hs_li.comp emb emb.injective
  have : Finite s := not_infinite_iff_finite.mp fun hinf ↦
    hno_emb ⟨Fin.valEmbedding.trans (Infinite.natEmbedding s)⟩
  let _ : Fintype s := Fintype.ofFinite s
  let m := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  have hmq : m ≤ q := by
    by_contra hlt
    exact hno_emb ⟨(Fin.castLEEmb (Nat.succ_le_of_lt (not_le.mp hlt))).trans e.toEmbedding⟩
  -- Step 3: Show `{d(b_i)}` spans `Ω¹_{K/K^p}` and apply the differential spanning criterion.
  let b : Fin m → K := fun i ↦ (uFn (e i)).val
  have hspanD : Submodule.span K
      (Set.range fun i ↦ KaehlerDifferential.D (frobeniusSubfield K p) K (b i)) = ⊤ := by
    rw [eq_top_iff, ← span_range_kaehlerDlog_eq_top (K := K) (p := p), ← hs_span,
      Submodule.span_le]
    rintro ω hω
    let idx : Fin m := e.symm ⟨ω, hω⟩
    have hidx : e idx = ⟨ω, hω⟩ := e.apply_symm_apply ⟨ω, hω⟩
    have hω_eq : ω = ((uFn (e idx))⁻¹ : Kˣ).val •
        KaehlerDifferential.D (frobeniusSubfield K p) K (b idx) := by
      dsimp only [b]
      rw [← smul_kaehlerDlog p (uFn (e idx)), smul_smul, Units.inv_mul, one_smul, huFn, hidx]
    rw [hω_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  exact hasImperfectionDegreeAtMost_of_adjoin_eq_top p hmq b
    (adjoin_frobeniusSubfield_eq_top_of_span_kaehlerD p b hspanD)

end MatsumuraEquivalence

section RatFuncWitness

/-- Over the rational function field $\mathbb{F}_p(X)$ for prime $p$, there exists an
$\mathbb{F}_p(X)^p$-derivation $\delta : \mathbb{F}_p(X) \to \mathbb{F}_p(X)$ sending $X$ to $1$. -/
theorem exists_derivation_X_eq_one_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    ∃ δ : Derivation (frobeniusSubfield (RatFunc (ZMod p)) p)
        (RatFunc (ZMod p)) (RatFunc (ZMod p)),
      δ RatFunc.X = 1 := by
  have hX : (RatFunc.X : RatFunc (ZMod p)) ∉
      (⊥ : IntermediateField (frobeniusSubfield (RatFunc (ZMod p)) p) (RatFunc (ZMod p))) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨r, hr⟩
    exact X_notMem_frobeniusSubfield_ratFunc_zmod p (hr ▸ r.2)
  obtain ⟨δ, _, hδX⟩ := exists_derivation_eq_one_of_notMem p ⊥ hX
  exact ⟨δ, hδX⟩

/-- For every prime $p$, $\Omega^1_{\mathbb{F}_p/\mathbb{F}_p}$ is finite-dimensional over
$\mathbb{F}_p$. -/
theorem finite_kaehlerDifferential_zmod (p : ℕ) [Fact p.Prime] :
    Module.Finite (ZMod p) Ω[ZMod p⁄ZMod p] :=
  (finite_kaehlerDifferential_iff_ershovDegree_ne_top (ZMod p) p).mpr
    (by rw [ershovDegree_zmod]; exact WithTop.zero_ne_top)

/-- For every prime $p$, $\dim_{\mathbb{F}_p} \Omega^1_{\mathbb{F}_p/\mathbb{F}_p} = 0$ (with
`Module.Free` and `PaperLib.Field.finite_kaehlerDifferential_zmod` over the field
$\mathbb{F}_p$). -/
@[scoped simp]
theorem finrank_kaehlerDifferential_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) Ω[ZMod p⁄ZMod p] = 0 := by
  have : Module.Finite (ZMod p) Ω[ZMod p⁄ZMod p] := finite_kaehlerDifferential_zmod p
  have h := ershovDegree_eq_finrank_kaehlerDifferential (ZMod p) p
  rw [ershovDegree_zmod] at h
  exact Nat.cast_eq_zero.mp h.symm

/-- For every prime $p$, $\Omega^1_{\mathbb{F}_p(X)/\mathbb{F}_p}$ is finite-dimensional over
$\mathbb{F}_p(X)$. -/
theorem finite_kaehlerDifferential_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    Module.Finite (RatFunc (ZMod p)) Ω[RatFunc (ZMod p)⁄ZMod p] :=
  finite_kaehlerDifferential_of_isTuplePBasis (isTuplePBasis_X_ratFunc_zmod p)

/-- For every prime $p$, $\dim_{\mathbb{F}_p(X)} \Omega^1_{\mathbb{F}_p(X)/\mathbb{F}_p} = 1$
(with `Module.Free` and `PaperLib.Field.finite_kaehlerDifferential_ratFunc_zmod` over
$\mathbb{F}_p(X)$). -/
@[scoped simp]
theorem finrank_kaehlerDifferential_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (RatFunc (ZMod p)) Ω[RatFunc (ZMod p)⁄ZMod p] = 1 :=
  finrank_kaehlerDifferential_eq_of_isTuplePBasis (isTuplePBasis_X_ratFunc_zmod p)

-- Sanity check on `RatFunc (ZMod 2)`: basis evaluation and equivalence compatibility.
example :
    let hb := isTuplePBasis_X_ratFunc_zmod 2
    IsTuplePBasis.kaehlerBasis hb 0 =
      KaehlerDifferential.D (ZMod 2) (RatFunc (ZMod 2)) RatFunc.X :=
  IsTuplePBasis.kaehlerBasis_apply (isTuplePBasis_X_ratFunc_zmod 2) 0

end RatFuncWitness

end PaperLib.Field
