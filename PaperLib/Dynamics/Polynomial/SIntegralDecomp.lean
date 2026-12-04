module

public import PaperLib.Dynamics.Polynomial.CompositionRigidity
public import PaperLib.Dynamics.Polynomial.SIntegerOrbit
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.Meta.Megatheorem

/-!
# Ghioca–Tucker–Zieve $S$-Integral Curve Decomposition and Three-Step Rigidity

Formalization of the Ghioca–Tucker–Zieve $S$-integral polynomial curve decomposition theorem
(`PaperLib.NumberField.ghiocaTuckerZieve_sIntegralDecomp`) over algebraic closures and arbitrary
algebraically closed extensions of number fields, together with $K$-algebra pushforward
functoriality, three-step polynomial composition rigidity reductions, finite-set pigeonhole
sequence extractions, and positive and hypothesis-sharpness witnesses over $\mathbb{Q}$ under
standard Lean axioms.

## Main declarations
- In `PaperLib.NumberField`: `GhiocaTuckerZieveSIntegralDecomp`,
  `ghiocaTuckerZieveSIntegralDecomp_def`, `ghiocaTuckerZieveSIntegralDecomp_iff`,
  `GhiocaTuckerZieveSIntegralDecomp.of_algHom`,
  `GhiocaTuckerZieveSIntegralDecomp.exists_finset_one_le_natDegree`,
  `GhiocaTuckerZieveSIntegralDecomp.exists_infinite_isGTZDecomposableWith_of_seq`,
  `GhiocaTuckerZieveSIntegralDecomp.exists_infinite_linear_comp_eq_of_seq`: GTZ
  $S$-integral curve decomposition specification, functoriality, and conditional sequence
  extractions under standard Lean axioms.
- `PaperLib.NumberField.ghiocaTuckerZieve_sIntegralDecomp`,
  `PaperLib.NumberField.ghiocaTuckerZieveSIntegralDecomp_rat`,
  `PaperLib.NumberField.ghiocaTuckerZieveSIntegralDecomp_of_isAlgClosed`,
  `PaperLib.NumberField.exists_finset_one_le_natDegree_isGTZDecomposableWith`,
  `PaperLib.NumberField.exists_infinite_isGTZDecomposableWith_of_seq`,
  `PaperLib.NumberField.exists_infinite_linear_comp_eq_of_seq`: canonical Ghioca–Tucker–Zieve
  $S$-integral curve decomposition megatheorem and `@[megatheorem_corollary]` consequences over
  arbitrary algebraically closed extensions.
- `PaperLib.Polynomial.IsGTZDecomposableWith.map_algHom`,
  `PaperLib.Polynomial.exists_linear_comp_eq_of_isGTZDecomposableWith_pair`,
  `PaperLib.Polynomial.exists_comp_linear_eq_of_isGTZDecomposableWith_pair`,
  `PaperLib.Polynomial.exists_linear_comp_eq_of_isGTZDecomposableWith_seq`,
  `PaperLib.Polynomial.exists_infinite_isGTZDecomposableWith_of_finset`,
  `PaperLib.Polynomial.exists_infinite_linear_comp_eq_of_finset`: pushforward, three-step rigidity,
  and pigeonhole reductions under standard Lean axioms.
- `PaperLib.NumberField.infinite_sIntegral_solutions_X_sq_add_X_sq_rat`,
  `PaperLib.Polynomial.isGTZDecomposableWith_X_sq_add_X_sq_rat`,
  `PaperLib.NumberField.exists_infinite_sIntegral_solutions_and_gtzDecomp_rat`,
  `PaperLib.NumberField.infinite_sIntegral_solutions_X_sq_X_cube_rat`,
  `PaperLib.Polynomial.not_isGTZDecomposableWith_X_sq_X_cube_forall`,
  `PaperLib.NumberField.exists_infinite_sIntegral_solutions_not_gtzDecomp_rat`,
  `PaperLib.NumberField.exists_infinite_sIntegral_solutions_natDegree_one_two_rat`,
  `PaperLib.Polynomial.isGTZDecomposableWith_X_of_natDegree_eq_one`,
  `PaperLib.Polynomial.isGTZDecomposableWith_one`,
  `PaperLib.Polynomial.not_exists_linear_comp_eq_X_sq_X_cube_one`: base-case and sharpness witnesses
  under standard Lean axioms.

## References
- D. Ghioca, T. J. Tucker, and M. E. Zieve, *Intersections of polynomial orbits, and a dynamical
  Mordell–Lang conjecture*, *Invent. Math.* **171** (2008), no. 2, 463–483,
  DOI: `10.1007/s00222-007-0087-5` (arXiv: `0705.1954`).
- Yu. Bilu and R. F. Tichy, *The Diophantine equation $f(x) = g(y)$*, *Acta Arith.* **95**
  (2000), no. 3, 261–288, DOI: `10.4064/aa-95-3-261-288`.
- J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer (2007), DOI: `10.1007/978-0-387-69904-2`.
- J. P. Bell, D. Ghioca, and T. J. Tucker, *The Dynamical Mordell–Lang Conjecture*, Mathematical
  Surveys and Monographs **210**, Amer. Math. Soc. (2016), DOI: `10.1090/surv/210`.
-/

public section

universe u v

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Pushforward of `Polynomial.IsGTZDecomposableWith` along any $K$-algebra homomorphism
$\sigma : L_1 \to L_2$ between extension fields of $K$. -/
theorem IsGTZDecomposableWith.map_algHom {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (σ : L₁ →ₐ[K] L₂) {F G : K[X]} {H : L₁[X]}
    (h : IsGTZDecomposableWith L₁ F G H) :
    IsGTZDecomposableWith L₂ F G (H.map σ.toRingHom) := by
  rcases (isGTZDecomposableWith_iff L₁ F G H).mp h with ⟨E, a, b, c, ha, hb, hc, hF, hG⟩
  have hinj : Function.Injective σ.toRingHom := σ.toRingHom.injective
  refine (isGTZDecomposableWith_iff L₂ F G (H.map σ.toRingHom)).mpr
    ⟨E.map σ.toRingHom, a.map σ.toRingHom, b.map σ.toRingHom, c.map σ.toRingHom,
      by rwa [natDegree_map_eq_of_injective hinj],
      by rwa [natDegree_map_eq_of_injective hinj],
      by rwa [natDegree_map_eq_of_injective hinj], ?_, ?_⟩
  · have hmap : σ.toRingHom.comp (algebraMap K L₁) = algebraMap K L₂ := by
      ext x; exact σ.commutes x
    have hm := congrArg (Polynomial.map σ.toRingHom) hF
    simpa only [Polynomial.map_map, hmap, Polynomial.map_comp] using hm
  · have hmap : σ.toRingHom.comp (algebraMap K L₁) = algebraMap K L₂ := by
      ext x; exact σ.commutes x
    have hm := congrArg (Polynomial.map σ.toRingHom) hG
    simpa only [Polynomial.map_map, hmap, Polynomial.map_comp] using hm

end PaperLib.Polynomial

namespace PaperLib.NumberField

open _root_.NumberField

/-- Specification of the Ghioca–Tucker–Zieve $S$-integral curve decomposition property
(D. Ghioca, T. J. Tucker, and M. E. Zieve, *Invent. Math.* **171** (2008), no. 2, 463–483,
Corollary 2.2, DOI: `10.1007/s00222-007-0087-5`) for a number field $K$ and extension $L / K$:
some finite $\mathcal{H} \subset L[X]$ contains an inner factor $H$ for every equal-degree
nonconstant equation $F(x) = G(y)$ over $K$ with infinitely many $S$-integral solutions in
$\mathcal{O}_{K, S}^2$. -/
@[expose] def GhiocaTuckerZieveSIntegralDecomp (K L : Type*) [Field K] [NumberField K] [Field L]
    [Algebra K L] : Prop :=
  ∃ ℋ : Finset L[X],
    ∀ (S : Finset (FinitePlace K)) (F G : K[X]),
      1 < F.natDegree → F.natDegree = G.natDegree →
      {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
        F.eval p.1 = G.eval p.2}.Infinite →
      ∃ H ∈ ℋ, _root_.Polynomial.IsGTZDecomposableWith L F G H

/-- Definitional equality for `PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`. -/
lemma ghiocaTuckerZieveSIntegralDecomp_def (K L : Type*) [Field K] [NumberField K] [Field L]
    [Algebra K L] :
    GhiocaTuckerZieveSIntegralDecomp K L =
      (∃ ℋ : Finset L[X],
        ∀ (S : Finset (FinitePlace K)) (F G : K[X]),
          1 < F.natDegree → F.natDegree = G.natDegree →
          {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
            F.eval p.1 = G.eval p.2}.Infinite →
          ∃ H ∈ ℋ, _root_.Polynomial.IsGTZDecomposableWith L F G H) :=
  rfl

/-- Characterization of `PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`. -/
@[grind =]
theorem ghiocaTuckerZieveSIntegralDecomp_iff (K L : Type*) [Field K] [NumberField K] [Field L]
    [Algebra K L] :
    GhiocaTuckerZieveSIntegralDecomp K L ↔
      ∃ ℋ : Finset L[X],
        ∀ (S : Finset (FinitePlace K)) (F G : K[X]),
          1 < F.natDegree → F.natDegree = G.natDegree →
          {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
            F.eval p.1 = G.eval p.2}.Infinite →
          ∃ H ∈ ℋ, _root_.Polynomial.IsGTZDecomposableWith L F G H :=
  Iff.rfl

/-- Pushforward of `PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp` along any $K$-algebra
homomorphism $\sigma : L_1 \to L_2$ between extension fields of $K$. -/
theorem GhiocaTuckerZieveSIntegralDecomp.of_algHom {K L₁ L₂ : Type*} [Field K] [NumberField K]
    [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂] (σ : L₁ →ₐ[K] L₂)
    (hGTZ : GhiocaTuckerZieveSIntegralDecomp K L₁) :
    GhiocaTuckerZieveSIntegralDecomp K L₂ := by
  classical
  obtain ⟨ℋ, hℋ⟩ := (ghiocaTuckerZieveSIntegralDecomp_iff K L₁).mp hGTZ
  refine ⟨ℋ.image (_root_.Polynomial.map σ.toRingHom), fun S F G hdeg hdegeq hinf ↦ ?_⟩
  obtain ⟨H, hH, hdec⟩ := hℋ S F G hdeg hdegeq hinf
  exact ⟨H.map σ.toRingHom, Finset.mem_image_of_mem _ hH,
    PaperLib.Polynomial.IsGTZDecomposableWith.map_algHom σ hdec⟩

/-- Conditional degree-filtered extraction from
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`: every inner polynomial $H \in \mathcal{H}$
can be taken to satisfy $\mathrm{natDegree}(H) \ge 1$. -/
theorem GhiocaTuckerZieveSIntegralDecomp.exists_finset_one_le_natDegree
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
    (hGTZ : GhiocaTuckerZieveSIntegralDecomp K L) :
    ∃ ℋ : Finset L[X],
      (∀ H ∈ ℋ, 1 ≤ H.natDegree) ∧
      ∀ (S : Finset (FinitePlace K)) (F G : K[X]),
        1 < F.natDegree → F.natDegree = G.natDegree →
        {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
          F.eval p.1 = G.eval p.2}.Infinite →
        ∃ H ∈ ℋ, _root_.Polynomial.IsGTZDecomposableWith L F G H := by
  classical
  obtain ⟨ℋ, hℋ⟩ := (ghiocaTuckerZieveSIntegralDecomp_iff K L).mp hGTZ
  refine ⟨ℋ.filter (fun H ↦ 1 ≤ H.natDegree), fun H hH ↦ (Finset.mem_filter.mp hH).2, ?_⟩
  intro S F G hdeg hdegeq hinf
  obtain ⟨H, hH, hdec⟩ := hℋ S F G hdeg hdegeq hinf
  obtain ⟨_, a, _, _, ha, _, _, hF, _⟩ :=
    (_root_.Polynomial.isGTZDecomposableWith_iff L F G H).mp hdec
  exact ⟨H, Finset.mem_filter.mpr ⟨hH, _root_.Polynomial.one_le_natDegree_right_of_map_eq_comp_comp
    (RingHom.injective (algebraMap K L)) (by omega) ha hF⟩, hdec⟩

/-- **Ghioca–Tucker–Zieve $S$-Integral Curve Decomposition** (D. Ghioca, T. J. Tucker, and
M. E. Zieve, *Intersections of polynomial orbits, and a dynamical Mordell–Lang conjecture*,
*Invent. Math.* **171** (2008), no. 2, 463–483, Corollary 2.2, DOI: `10.1007/s00222-007-0087-5`;
proved via C. L. Siegel's theorem on $S$-integral points on affine curves and Yu. Bilu and
R. F. Tichy, *The Diophantine equation $f(x) = g(y)$*, *Acta Arith.* **95** (2000), no. 3,
261–288, Theorem 1.1, DOI: `10.4064/aa-95-3-261-288`): for every algebraic number field $K$,
there exists a finite set $\mathcal{H} \subset \overline{K}[X]$ depending only on $K$ such that for
every finite set $S$ of finite places of $K$ and all polynomials $F, G \in K[X]$ with
$\mathrm{natDegree}(F) = \mathrm{natDegree}(G) > 1$ whose equation $F(x) = G(y)$ admits infinitely
many solutions in $\mathcal{O}_{K, S}^2$, $(F, G)$ is Ghioca–Tucker–Zieve decomposable over
$\overline{K}$ with some $H \in \mathcal{H}$. -/
public megatheorem ghiocaTuckerZieve_sIntegralDecomp (K : Type u) [Field K] [NumberField K] :
    GhiocaTuckerZieveSIntegralDecomp K (AlgebraicClosure K)

/-- **Ghioca–Tucker–Zieve $S$-integral curve decomposition over $\mathbb{Q}$**: the pair
$(\mathbb{Q}, \overline{\mathbb{Q}})$ satisfies
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`. -/
@[megatheorem_corollary]
theorem ghiocaTuckerZieveSIntegralDecomp_rat :
    GhiocaTuckerZieveSIntegralDecomp ℚ (AlgebraicClosure ℚ) :=
  ghiocaTuckerZieve_sIntegralDecomp ℚ

/-- **Ghioca–Tucker–Zieve $S$-integral curve decomposition over algebraically closed extensions**:
every algebraic number field $K$ and algebraically closed extension field $L / K$ satisfy
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp K L`. -/
@[megatheorem_corollary]
theorem ghiocaTuckerZieveSIntegralDecomp_of_isAlgClosed (K : Type u) (L : Type v)
    [Field K] [NumberField K] [Field L] [IsAlgClosed L] [Algebra K L] :
    GhiocaTuckerZieveSIntegralDecomp K L :=
  (ghiocaTuckerZieve_sIntegralDecomp K).of_algHom (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] L)

/-- Degree-filtered Ghioca–Tucker–Zieve $S$-integral curve decomposition over any algebraically
closed extension $L / K$ of a number field $K$. -/
@[megatheorem_corollary]
theorem exists_finset_one_le_natDegree_isGTZDecomposableWith (K : Type u) (L : Type v)
    [Field K] [NumberField K] [Field L] [IsAlgClosed L] [Algebra K L] :
    ∃ ℋ : Finset L[X],
      (∀ H ∈ ℋ, 1 ≤ H.natDegree) ∧
      ∀ (S : Finset (FinitePlace K)) (F G : K[X]),
        1 < F.natDegree → F.natDegree = G.natDegree →
        {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
          F.eval p.1 = G.eval p.2}.Infinite →
        ∃ H ∈ ℋ, _root_.Polynomial.IsGTZDecomposableWith L F G H :=
  (ghiocaTuckerZieveSIntegralDecomp_of_isAlgClosed K L).exists_finset_one_le_natDegree

end PaperLib.NumberField

namespace PaperLib.Polynomial

open _root_.Polynomial

section RigidityExtraction

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

private lemma exists_linear_comp_eq_pair_aux
    {F₁ G₁ F₂ G₂ Ft Gt : K[X]} {H : L[X]}
    (hF₁deg : 1 ≤ F₁.natDegree) (hFtdeg : 1 ≤ Ft.natDegree)
    (hF₂ : F₂ = Ft.comp F₁) (hG₂ : G₂ = Gt.comp G₁)
    (h₁ : IsGTZDecomposableWith L F₁ G₁ H) (h₂ : IsGTZDecomposableWith L F₂ G₂ H) :
    ∃ l : L[X], l.natDegree = 1 ∧
      Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l.linearInv ∧
      (Ft.map (algebraMap K L)).comp l = Gt.map (algebraMap K L) := by
  obtain ⟨E₁, a₁, b₁, c₁, ha₁, hb₁, hc₁, hF₁, hG₁⟩ := (isGTZDecomposableWith_iff L F₁ G₁ H).mp h₁
  obtain ⟨E₂, a₂, b₂, c₂, ha₂, hb₂, hc₂, hF₂m, hG₂m⟩ := (isGTZDecomposableWith_iff L F₂ G₂ H).mp h₂
  have hinj := RingHom.injective (algebraMap K L)
  have hE₁ := one_le_natDegree_left_of_map_eq_comp_comp hinj hF₁deg ha₁ hF₁
  have hH := one_le_natDegree_right_of_map_eq_comp_comp hinj hF₁deg ha₁ hF₁
  have hGtdeg : 1 ≤ Gt.natDegree := by
    have hmul : Ft.natDegree * F₁.natDegree = Gt.natDegree * G₁.natDegree := by
      rw [← natDegree_comp, ← hF₂, h₂.natDegree_eq, hG₂, natDegree_comp]
    rw [← h₁.natDegree_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hF₁deg hmul ▸ hFtdeg
  let FtL := Ft.map (algebraMap K L)
  let GtL := Gt.map (algebraMap K L)
  have hFtLdeg : 1 ≤ FtL.natDegree := by
    simpa only [FtL, natDegree_map_eq_of_injective hinj] using hFtdeg
  have hGtLdeg : 1 ≤ GtL.natDegree := by
    simpa only [GtL, natDegree_map_eq_of_injective hinj] using hGtdeg
  have hF₂eq : (FtL.comp E₁).comp (H.comp a₁) = E₂.comp (H.comp a₂) := by
    have hm := congrArg (Polynomial.map (algebraMap K L)) hF₂
    rw [Polynomial.map_comp, hF₂m, hF₁] at hm
    simpa only [FtL, comp_assoc] using hm.symm
  obtain ⟨u, hu_deg, _, _, hu⟩ := exists_linear_of_comp_eq_comp
    (by rw [natDegree_comp]; exact Nat.mul_le_mul hFtLdeg hE₁)
    (by rw [natDegree_comp, ha₂, mul_one]; exact hH)
    (by rw [natDegree_comp, natDegree_comp, ha₁, ha₂]) hF₂eq
  have hG₂eq : (GtL.comp E₁).comp ((c₁.comp H).comp b₁) = E₂.comp ((c₂.comp H).comp b₂) := by
    have hm := congrArg (Polynomial.map (algebraMap K L)) hG₂
    rw [Polynomial.map_comp, hG₂m, hG₁] at hm
    simpa only [GtL, comp_assoc] using hm.symm
  obtain ⟨v, hv_deg, _, _, hv⟩ := exists_linear_of_comp_eq_comp
    (by rw [natDegree_comp]; exact Nat.mul_le_mul hGtLdeg hE₁)
    (by rw [natDegree_comp, natDegree_comp, hc₂, hb₂, one_mul, mul_one]; exact hH)
    (by rw [natDegree_comp, natDegree_comp, natDegree_comp, natDegree_comp, hc₁, hc₂, hb₁, hb₂])
    hG₂eq
  have hFGeq : FtL.comp (E₁.comp u) = GtL.comp (E₁.comp v) := by
    rw [← comp_assoc, ← comp_assoc, hu, hv]
  obtain ⟨l, hl_deg, hl_eq, _, hl_comp⟩ := exists_linear_of_comp_eq_comp hFtLdeg
    (by rw [natDegree_comp, hv_deg, mul_one]; exact hE₁)
    (by rw [natDegree_comp, natDegree_comp, hu_deg, hv_deg]) hFGeq
  exact ⟨l, hl_deg, hl_eq, hl_comp⟩

/-- **Three-Step Composition Rigidity Extraction**: over a characteristic-zero extension $L / K$,
if $F_2 = \tilde{F} \circ F_1$ and $G_2 = \tilde{G} \circ G_1$ over $K$ with
$\mathrm{natDegree}(F_1) \ge 1$ and $\mathrm{natDegree}(\tilde{F}) \ge 1$, and both $(F_1, G_1)$
and $(F_2, G_2)$ satisfy `Polynomial.IsGTZDecomposableWith` with the same inner polynomial
$H \in L[X]$, then $\tilde{F}_L = \tilde{G}_L \circ l_1$ for some linear $l_1 \in L[X]$. -/
theorem exists_linear_comp_eq_of_isGTZDecomposableWith_pair
    {F₁ G₁ F₂ G₂ Ft Gt : K[X]} {H : L[X]}
    (hF₁deg : 1 ≤ F₁.natDegree) (hFtdeg : 1 ≤ Ft.natDegree)
    (hF₂ : F₂ = Ft.comp F₁) (hG₂ : G₂ = Gt.comp G₁)
    (h₁ : IsGTZDecomposableWith L F₁ G₁ H)
    (h₂ : IsGTZDecomposableWith L F₂ G₂ H) :
    ∃ l₁ : L[X], l₁.natDegree = 1 ∧
      Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l₁ := by
  obtain ⟨l, hl_deg, hl_eq, _⟩ :=
    exists_linear_comp_eq_pair_aux hF₁deg hFtdeg hF₂ hG₂ h₁ h₂
  exact ⟨l.linearInv, natDegree_linearInv hl_deg, hl_eq⟩

/-- Symmetric three-step composition rigidity extraction: under the hypotheses of
`PaperLib.Polynomial.exists_linear_comp_eq_of_isGTZDecomposableWith_pair`, there exists a linear
$l_2 \in L[X]$ ($\mathrm{natDegree}(l_2) = 1$) such that $\tilde{F}_L \circ l_2 = \tilde{G}_L$. -/
theorem exists_comp_linear_eq_of_isGTZDecomposableWith_pair
    {F₁ G₁ F₂ G₂ Ft Gt : K[X]} {H : L[X]}
    (hF₁deg : 1 ≤ F₁.natDegree) (hFtdeg : 1 ≤ Ft.natDegree)
    (hF₂ : F₂ = Ft.comp F₁) (hG₂ : G₂ = Gt.comp G₁)
    (h₁ : IsGTZDecomposableWith L F₁ G₁ H)
    (h₂ : IsGTZDecomposableWith L F₂ G₂ H) :
    ∃ l₂ : L[X], l₂.natDegree = 1 ∧
      (Ft.map (algebraMap K L)).comp l₂ = Gt.map (algebraMap K L) := by
  obtain ⟨l, hl_deg, _, hl_comp⟩ :=
    exists_linear_comp_eq_pair_aux hF₁deg hFtdeg hF₂ hG₂ h₁ h₂
  exact ⟨l, hl_deg, hl_comp⟩

/-- Sequence specialization of three-step rigidity: if $F, G : \mathbb{N} \to K[X]$ share an
inner factor $H \in L[X]$ at $k$ and $l$ with $F(l) = \tilde{F} \circ F(k)$,
$G(l) = \tilde{G} \circ G(k)$, $\mathrm{natDegree}(F(k)) \ge 1$, and
$\mathrm{natDegree}(\tilde{F}) \ge 1$, then $\tilde{F}_L = \tilde{G}_L \circ l_1$ for some linear
$l_1 \in L[X]$. -/
theorem exists_linear_comp_eq_of_isGTZDecomposableWith_seq
    {F G : ℕ → K[X]} {k l : ℕ} {Ft Gt : K[X]} {H : L[X]}
    (hFk : 1 ≤ (F k).natDegree) (hFt : 1 ≤ Ft.natDegree)
    (hFl : F l = Ft.comp (F k)) (hGl : G l = Gt.comp (G k))
    (hk : IsGTZDecomposableWith L (F k) (G k) H)
    (hl : IsGTZDecomposableWith L (F l) (G l) H) :
    ∃ l₁ : L[X], l₁.natDegree = 1 ∧
      Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l₁ :=
  exists_linear_comp_eq_of_isGTZDecomposableWith_pair hFk hFt hFl hGl hk hl

end RigidityExtraction

/-- Pigeonhole extraction: if every $(F(k), G(k))$ ($k \in \mathbb{N}$) satisfies
`Polynomial.IsGTZDecomposableWith` with some $H$ in a finite set $\mathcal{H} \subset L[X]$,
then some $H \in \mathcal{H}$ serves for infinitely many $k \in \mathbb{N}$. -/
theorem exists_infinite_isGTZDecomposableWith_of_finset
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ℋ : Finset L[X]} {F G : ℕ → K[X]}
    (hdecomp : ∀ k : ℕ, ∃ H ∈ ℋ, IsGTZDecomposableWith L (F k) (G k) H) :
    ∃ H ∈ ℋ, {k : ℕ | IsGTZDecomposableWith L (F k) (G k) H}.Infinite := by
  by_contra! hfin
  have hcov : (Set.univ : Set ℕ) ⊆
      ⋃ H ∈ (ℋ : Set L[X]), {k : ℕ | IsGTZDecomposableWith L (F k) (G k) H} := by
    intro k _
    obtain ⟨H, hH, hk⟩ := hdecomp k
    exact Set.mem_biUnion hH hk
  exact Set.infinite_univ ((ℋ.finite_toSet.biUnion fun H hH ↦ hfin H hH).subset hcov)

/-- Pigeonhole and three-step rigidity extraction for sequences: if $(F(k), G(k))$
satisfies `Polynomial.IsGTZDecomposableWith` over a characteristic-zero extension $L / K$ with an
inner factor in $\mathcal{H} \subset L[X]$, $\mathrm{natDegree}(F(k)) \ge 1$, and transition
factors $(\tilde{F}, \tilde{G})$ exist for $k < l$ with $\mathrm{natDegree}(\tilde{F}) \ge 1$,
then some $k_0 \in \mathbb{N}$ admits infinitely many $l > k_0$ with
$\tilde{F}_L = \tilde{G}_L \circ l_1$ for a linear $l_1 \in L[X]$. -/
theorem exists_infinite_linear_comp_eq_of_finset
    {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    {ℋ : Finset L[X]} {F G : ℕ → K[X]}
    (hdeg : ∀ k : ℕ, 1 ≤ (F k).natDegree)
    (hdecomp : ∀ k : ℕ, ∃ H ∈ ℋ, IsGTZDecomposableWith L (F k) (G k) H)
    (htrans : ∀ {k l : ℕ}, k < l →
      ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧ F l = Ft.comp (F k) ∧ G l = Gt.comp (G k)) :
    ∃ k₀ : ℕ, {l : ℕ | k₀ < l ∧ ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧
      F l = Ft.comp (F k₀) ∧ G l = Gt.comp (G k₀) ∧
      ∃ l₁ : L[X], l₁.natDegree = 1 ∧
        Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l₁}.Infinite := by
  obtain ⟨H, _, hHinf⟩ := exists_infinite_isGTZDecomposableWith_of_finset hdecomp
  obtain ⟨k₀, hk₀⟩ := hHinf.nonempty
  refine ⟨k₀, (hHinf.sdiff (Set.finite_Iic k₀)).mono fun l hl ↦ ?_⟩
  have hkl : k₀ < l := Nat.lt_of_not_ge (fun hle ↦ hl.2 hle)
  obtain ⟨Ft, Gt, hFtdeg, hFl, hGl⟩ := htrans hkl
  exact ⟨hkl, Ft, Gt, hFtdeg, hFl, hGl,
    exists_linear_comp_eq_of_isGTZDecomposableWith_pair (hdeg k₀) hFtdeg hFl hGl hk₀ hl.1⟩

end PaperLib.Polynomial

namespace PaperLib.NumberField

open _root_.NumberField

/-- Conditional pigeonhole inner-factor extraction from
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`: for any sequence $(F(k), G(k))$ over $K$
of equal degree $> 1$ with infinitely many $S$-integral solutions for each $k$, some $H \in L[X]$
with $\mathrm{natDegree}(H) \ge 1$ witnesses `Polynomial.IsGTZDecomposableWith` for infinitely many
$k \in \mathbb{N}$. -/
theorem GhiocaTuckerZieveSIntegralDecomp.exists_infinite_isGTZDecomposableWith_of_seq
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
    (hGTZ : GhiocaTuckerZieveSIntegralDecomp K L) (S : Finset (FinitePlace K))
    {F G : ℕ → K[X]} (hdeg : ∀ k : ℕ, 1 < (F k).natDegree)
    (hdegeq : ∀ k : ℕ, (F k).natDegree = (G k).natDegree)
    (hinf : ∀ k : ℕ, {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
      (F k).eval p.1 = (G k).eval p.2}.Infinite) :
    ∃ H : L[X], 1 ≤ H.natDegree ∧
      {k : ℕ | _root_.Polynomial.IsGTZDecomposableWith L (F k) (G k) H}.Infinite := by
  obtain ⟨ℋ, hℋdeg, hℋ⟩ := hGTZ.exists_finset_one_le_natDegree
  obtain ⟨H, hH, hHinf⟩ := PaperLib.Polynomial.exists_infinite_isGTZDecomposableWith_of_finset
    fun k ↦ hℋ S (F k) (G k) (hdeg k) (hdegeq k) (hinf k)
  exact ⟨H, hℋdeg H hH, hHinf⟩

/-- Conditional pigeonhole and three-step rigidity reduction from
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`: given a sequence $(F(k), G(k))$ over $K$
of equal degree $> 1$ with infinitely many $S$-integral solutions for each $k$ and nonconstant
transition factors $F(l) = \tilde{F} \circ F(k)$, $G(l) = \tilde{G} \circ G(k)$ for $k < l$, some
$k_0 \in \mathbb{N}$ admits infinitely many $l > k_0$ with $\tilde{F}_L = \tilde{G}_L \circ l_1$
for a linear $l_1 \in L[X]$. -/
theorem GhiocaTuckerZieveSIntegralDecomp.exists_infinite_linear_comp_eq_of_seq
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
    (hGTZ : GhiocaTuckerZieveSIntegralDecomp K L) (S : Finset (FinitePlace K))
    {F G : ℕ → K[X]} (hdeg : ∀ k : ℕ, 1 < (F k).natDegree)
    (hdegeq : ∀ k : ℕ, (F k).natDegree = (G k).natDegree)
    (hinf : ∀ k : ℕ, {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
      (F k).eval p.1 = (G k).eval p.2}.Infinite)
    (htrans : ∀ {k l : ℕ}, k < l →
      ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧ F l = Ft.comp (F k) ∧ G l = Gt.comp (G k)) :
    ∃ k₀ : ℕ, {l : ℕ | k₀ < l ∧ ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧
      F l = Ft.comp (F k₀) ∧ G l = Gt.comp (G k₀) ∧
      ∃ l₁ : L[X], l₁.natDegree = 1 ∧
        Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l₁}.Infinite := by
  have : CharZero L := ⟨fun m n h ↦
    Nat.cast_injective (RingHom.injective (algebraMap K L) (by simpa only [map_natCast] using h))⟩
  obtain ⟨ℋ, _, hℋ⟩ := hGTZ.exists_finset_one_le_natDegree
  exact PaperLib.Polynomial.exists_infinite_linear_comp_eq_of_finset
    (fun k ↦ Nat.le_of_lt (hdeg k))
    (fun k ↦ hℋ S (F k) (G k) (hdeg k) (hdegeq k) (hinf k))
    htrans

/-- Pigeonhole inner-factor extraction for sequences of equal-degree $> 1$ $S$-integral polynomial
equations over a number field $K$ and an algebraically closed extension $L / K$. -/
@[megatheorem_corollary]
theorem exists_infinite_isGTZDecomposableWith_of_seq {K : Type u} (L : Type v)
    [Field K] [NumberField K] [Field L] [IsAlgClosed L] [Algebra K L]
    (S : Finset (FinitePlace K)) {F G : ℕ → K[X]}
    (hdeg : ∀ k : ℕ, 1 < (F k).natDegree)
    (hdegeq : ∀ k : ℕ, (F k).natDegree = (G k).natDegree)
    (hinf : ∀ k : ℕ, {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
      (F k).eval p.1 = (G k).eval p.2}.Infinite) :
    ∃ H : L[X], 1 ≤ H.natDegree ∧
      {k : ℕ | _root_.Polynomial.IsGTZDecomposableWith L (F k) (G k) H}.Infinite :=
  (ghiocaTuckerZieveSIntegralDecomp_of_isAlgClosed K L).exists_infinite_isGTZDecomposableWith_of_seq
    S hdeg hdegeq hinf

/-- Pigeonhole and three-step rigidity reduction for sequences of equal-degree $> 1$ $S$-integral
polynomial equations over a number field $K$ and an algebraically closed extension $L / K$. -/
@[megatheorem_corollary]
theorem exists_infinite_linear_comp_eq_of_seq {K : Type u} (L : Type v)
    [Field K] [NumberField K] [Field L] [IsAlgClosed L] [Algebra K L]
    (S : Finset (FinitePlace K)) {F G : ℕ → K[X]}
    (hdeg : ∀ k : ℕ, 1 < (F k).natDegree)
    (hdegeq : ∀ k : ℕ, (F k).natDegree = (G k).natDegree)
    (hinf : ∀ k : ℕ, {p : K × K | p.1 ∈ sIntegerSubring S ∧ p.2 ∈ sIntegerSubring S ∧
      (F k).eval p.1 = (G k).eval p.2}.Infinite)
    (htrans : ∀ {k l : ℕ}, k < l →
      ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧ F l = Ft.comp (F k) ∧ G l = Gt.comp (G k)) :
    ∃ k₀ : ℕ, {l : ℕ | k₀ < l ∧ ∃ Ft Gt : K[X], 1 ≤ Ft.natDegree ∧
      F l = Ft.comp (F k₀) ∧ G l = Gt.comp (G k₀) ∧
      ∃ l₁ : L[X], l₁.natDegree = 1 ∧
        Ft.map (algebraMap K L) = (Gt.map (algebraMap K L)).comp l₁}.Infinite :=
  (ghiocaTuckerZieveSIntegralDecomp_of_isAlgClosed K L).exists_infinite_linear_comp_eq_of_seq
    S hdeg hdegeq hinf htrans

/-- Positive $S$-integral witness over $\mathbb{Q}$: $(x^2 + x)^2 = ((y - 1)^2 + (y - 1))^2$ admits
infinitely many $\emptyset$-integral solutions $((n : \mathbb{Q}), (n : \mathbb{Q}) + 1)$. -/
theorem infinite_sIntegral_solutions_X_sq_add_X_sq_rat :
    {p : ℚ × ℚ |
      p.1 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
      p.2 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
      ((_root_.Polynomial.X ^ 2 + _root_.Polynomial.X : ℚ[X]) ^ 2).eval p.1 =
        (((_root_.Polynomial.X - 1 : ℚ[X]) ^ 2 + (_root_.Polynomial.X - 1)) ^ 2).eval
          p.2}.Infinite := by
  let f : ℕ → ℚ × ℚ := fun n ↦ ((n : ℚ), ((n + 1 : ℕ) : ℚ))
  refine (Set.infinite_range_of_injective (f := f) fun m n hmn ↦
    Nat.cast_injective (congrArg Prod.fst hmn)).mono ?_
  rintro p ⟨n, rfl⟩
  refine ⟨?_, ?_, by simp [f]⟩
  · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) n
  · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) (n + 1)

/-- Degree-mismatch $\emptyset$-integral witness over $\mathbb{Q}$: $x^2 = y^3$ admits infinitely
many $\emptyset$-integral solutions $((n : \mathbb{Q})^3, (n : \mathbb{Q})^2)$. -/
theorem infinite_sIntegral_solutions_X_sq_X_cube_rat :
    {p : ℚ × ℚ |
      p.1 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
      p.2 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
      (_root_.Polynomial.X ^ 2 : ℚ[X]).eval p.1 =
        (_root_.Polynomial.X ^ 3 : ℚ[X]).eval p.2}.Infinite := by
  let f : ℕ → ℚ × ℚ := fun n ↦ ((n : ℚ) ^ 3, (n : ℚ) ^ 2)
  have hinj : Function.Injective f := fun m n hmn ↦
    Nat.pow_left_injective (by decide : 2 ≠ 0)
      (Nat.cast_injective (by simpa [f] using congrArg Prod.snd hmn : ((m ^ 2 : ℕ) : ℚ) = n ^ 2))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro p ⟨n, rfl⟩
  refine ⟨?_, ?_, by simp [f]; ring⟩
  · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) (n ^ 3 : ℕ)
  · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) (n ^ 2 : ℕ)

end PaperLib.NumberField

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Over any extension field $L / \mathbb{Q}$, the degree-$4$ pair
$((X^2 + X)^2, ((X - 1)^2 + (X - 1))^2)$ satisfies `Polynomial.IsGTZDecomposableWith` with
$H = X^2 + X$. -/
theorem isGTZDecomposableWith_X_sq_add_X_sq_rat (L : Type*) [Field L] [Algebra ℚ L] :
    IsGTZDecomposableWith L ((X ^ 2 + X : ℚ[X]) ^ 2) (((X - 1 : ℚ[X]) ^ 2 + (X - 1)) ^ 2)
      (X ^ 2 + X : L[X]) :=
  (isGTZDecomposableWith_iff L _ _ _).mpr
    ⟨X ^ 2, X, X - 1, X, natDegree_X, natDegree_X_sub_C 1, natDegree_X,
      by simp [pow_comp], by simp [pow_comp]⟩

/-- Over any field extension $L / K$, $(X^2, X^3)$ is not Ghioca–Tucker–Zieve decomposable with
any inner polynomial $H \in L[X]$. -/
theorem not_isGTZDecomposableWith_X_sq_X_cube_forall
    {K L : Type*} [Field K] [Field L] [Algebra K L] (H : L[X]) :
    ¬ IsGTZDecomposableWith L (X ^ 2 : K[X]) (X ^ 3 : K[X]) H := fun h ↦ by
  have hdeg := h.natDegree_eq
  simp at hdeg

/-- Over any field extension $L / K$, every pair of linear polynomials $F, G \in K[X]$
($\mathrm{natDegree}(F) = \mathrm{natDegree}(G) = 1$) satisfies `Polynomial.IsGTZDecomposableWith`
with $H = X \in L[X]$. -/
theorem isGTZDecomposableWith_X_of_natDegree_eq_one {K : Type*} (L : Type*)
    [Field K] [Field L] [Algebra K L] {F G : K[X]}
    (hF : F.natDegree = 1) (hG : G.natDegree = 1) :
    IsGTZDecomposableWith L F G (X : L[X]) := by
  have hinj := RingHom.injective (algebraMap K L)
  refine (isGTZDecomposableWith_iff L F G X).mpr
    ⟨X, F.map (algebraMap K L), G.map (algebraMap K L), X,
      by rwa [natDegree_map_eq_of_injective hinj],
      by rwa [natDegree_map_eq_of_injective hinj],
      natDegree_X, by simp, by simp⟩

/-- Over any field extension $L / K$, the constant pair $(1, 1)$ satisfies
`Polynomial.IsGTZDecomposableWith` with $H = X$. -/
theorem isGTZDecomposableWith_one {K L : Type*} [Field K] [Field L] [Algebra K L] :
    IsGTZDecomposableWith L (1 : K[X]) (1 : K[X]) (X : L[X]) :=
  (isGTZDecomposableWith_iff L _ _ _).mpr
    ⟨1, X, X, X, natDegree_X, natDegree_X, natDegree_X, by simp, by simp⟩

/-- Hypothesis-sharpness witness for three-step rigidity: over any extension $L / K$,
$F_1 = G_1 = 1$, $\tilde{F} = X^2$, $\tilde{G} = X^3$, and $H = X$ satisfy $1 = \tilde{F} \circ 1$,
$1 = \tilde{G} \circ 1$, $1 \le \mathrm{natDegree}(\tilde{F})$, and
`Polynomial.IsGTZDecomposableWith L 1 1 X`, yet $\tilde{F}_L \ne \tilde{G}_L \circ l_1$ for every
linear $l_1 \in L[X]$, proving that $\mathrm{natDegree}(F_1) \ge 1$ is sharp. -/
theorem not_exists_linear_comp_eq_X_sq_X_cube_one
    (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (1 : K[X]) = (X ^ 2 : K[X]).comp 1 ∧
      (1 : K[X]) = (X ^ 3 : K[X]).comp 1 ∧
      1 ≤ (X ^ 2 : K[X]).natDegree ∧
      IsGTZDecomposableWith L (1 : K[X]) (1 : K[X]) (X : L[X]) ∧
      ¬ ∃ l₁ : L[X], l₁.natDegree = 1 ∧
        (X ^ 2 : K[X]).map (algebraMap K L) = ((X ^ 3 : K[X]).map (algebraMap K L)).comp l₁ := by
  refine ⟨by simp, by simp, by simp, isGTZDecomposableWith_one, ?_⟩
  rintro ⟨l₁, hl₁, hcomp⟩
  have hdeg := congrArg natDegree hcomp
  simp [hl₁] at hdeg

end PaperLib.Polynomial

namespace PaperLib.NumberField

open _root_.NumberField

/-- Combined positive witness over $\mathbb{Q}$ (proved under standard Lean axioms): for any
extension $L / \mathbb{Q}$, $((X^2 + X)^2, ((X - 1)^2 + (X - 1))^2)$ and $H = X^2 + X \in L[X]$
give equal-degree quartic polynomials with infinitely many $\emptyset$-integral solutions in
$\mathcal{O}_{\mathbb{Q}, \emptyset}^2$ and `Polynomial.IsGTZDecomposableWith L F G H`. -/
theorem exists_infinite_sIntegral_solutions_and_gtzDecomp_rat
    (L : Type*) [Field L] [Algebra ℚ L] :
    ∃ (F G : ℚ[X]) (H : L[X]),
      1 < F.natDegree ∧ F.natDegree = G.natDegree ∧ 2 ≤ H.natDegree ∧
      {p : ℚ × ℚ | p.1 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        p.2 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        F.eval p.1 = G.eval p.2}.Infinite ∧
      _root_.Polynomial.IsGTZDecomposableWith L F G H := by
  have hF : (_root_.Polynomial.X ^ 2 + _root_.Polynomial.X : ℚ[X]).natDegree = 2 := by
    compute_degree!
  have hG : ((_root_.Polynomial.X - 1 : ℚ[X]) ^ 2 + (_root_.Polynomial.X - 1)).natDegree = 2 := by
    compute_degree!
  have hH : (_root_.Polynomial.X ^ 2 + _root_.Polynomial.X : L[X]).natDegree = 2 := by
    compute_degree!
  refine ⟨_, _, _, ?_, ?_, hH.ge, infinite_sIntegral_solutions_X_sq_add_X_sq_rat,
    PaperLib.Polynomial.isGTZDecomposableWith_X_sq_add_X_sq_rat L⟩
  · rw [_root_.Polynomial.natDegree_pow, hF]; decide
  · rw [_root_.Polynomial.natDegree_pow, _root_.Polynomial.natDegree_pow, hF, hG]

/-- Combined degree-mismatch sharpness witness over $\mathbb{Q}$: $(X^2, X^3)$ gives nonlinear
polynomials of unequal degrees admitting infinitely many $\emptyset$-integral solutions in
$\mathcal{O}_{\mathbb{Q}, \emptyset}^2$ while failing `Polynomial.IsGTZDecomposableWith` for
every $H \in L[X]$, showing that $\mathrm{natDegree}(F) = \mathrm{natDegree}(G)$ is sharp in
`PaperLib.NumberField.GhiocaTuckerZieveSIntegralDecomp`. -/
theorem exists_infinite_sIntegral_solutions_not_gtzDecomp_rat
    (L : Type*) [Field L] [Algebra ℚ L] :
    ∃ F G : ℚ[X],
      1 < F.natDegree ∧ 1 < G.natDegree ∧ F.natDegree ≠ G.natDegree ∧
      {p : ℚ × ℚ | p.1 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        p.2 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        F.eval p.1 = G.eval p.2}.Infinite ∧
      ∀ H : L[X], ¬ _root_.Polynomial.IsGTZDecomposableWith L F G H :=
  ⟨_root_.Polynomial.X ^ 2, _root_.Polynomial.X ^ 3, by simp, by simp, by simp,
    infinite_sIntegral_solutions_X_sq_X_cube_rat,
    PaperLib.Polynomial.not_isGTZDecomposableWith_X_sq_X_cube_forall⟩

/-- Degree-$1$ sharpness witness over $\mathbb{Q}$: $(X, X^2)$ satisfies $\mathrm{natDegree}(F) = 1$
and $\mathrm{natDegree}(G) = 2$ with infinitely many $\emptyset$-integral solutions
$((n : \mathbb{Q})^2, (n : \mathbb{Q})) \in \mathcal{O}_{\mathbb{Q}, \emptyset}^2$ while failing
`Polynomial.IsGTZDecomposableWith` for every $H \in L[X]$. -/
theorem exists_infinite_sIntegral_solutions_natDegree_one_two_rat
    (L : Type*) [Field L] [Algebra ℚ L] :
    ∃ F G : ℚ[X],
      F.natDegree = 1 ∧ G.natDegree = 2 ∧
      {p : ℚ × ℚ | p.1 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        p.2 ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) ∧
        F.eval p.1 = G.eval p.2}.Infinite ∧
      ∀ H : L[X], ¬ _root_.Polynomial.IsGTZDecomposableWith L F G H := by
  refine ⟨_root_.Polynomial.X, _root_.Polynomial.X ^ 2, _root_.Polynomial.natDegree_X, by simp, ?_,
    fun H h ↦ ?_⟩
  · let f : ℕ → ℚ × ℚ := fun n ↦ ((n : ℚ) ^ 2, (n : ℚ))
    refine (Set.infinite_range_of_injective (f := f) fun m n hmn ↦
      Nat.cast_injective (congrArg Prod.snd hmn)).mono ?_
    rintro p ⟨n, rfl⟩
    refine ⟨?_, ?_, by simp [f]⟩
    · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) (n ^ 2 : ℕ)
    · exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) n
  · have hdeg := h.natDegree_eq
    simp at hdeg

end PaperLib.NumberField
