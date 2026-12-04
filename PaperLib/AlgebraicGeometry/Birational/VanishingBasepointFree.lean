module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.RelativePositivity
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.Singularities

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import PaperLib.Meta.Megatheorem

/-!
# Kawamata–Viehweg Vanishing and Kawamata–Shokurov Basepoint-Free Theorems

Canonical characteristic-zero `megatheorem` pillars and `@[megatheorem_corollary]` consequences for
relative Kawamata–Viehweg vanishing (Kawamata 1982, Viehweg 1982) and the Kawamata–Shokurov
basepoint-free theorem (Kawamata 1984, Shokurov 1985), built directly on `RelativePositivity`,
`Singularities`, and `TauCeti`'s higher direct images `Scheme.Hom.higherDirectImage`.

## Main results

- `kawamata_viehweg_vanishing`: canonical Kawamata–Viehweg vanishing `megatheorem` pillar for
  $\mathbb{Q}$-Cartier Weil divisors on relative klt pairs in characteristic zero.
- `kawamata_shokurov_basepointFree`: canonical Kawamata–Shokurov basepoint-free `megatheorem`
  pillar for relatively nef Cartier divisors on relative klt pairs in characteristic zero.
- Standard `@[megatheorem_corollary]` consequences:
  `kawamata_viehweg_and_basepointFree_specializations`,
  `kawamata_shokurov_logFano_basepointFree_and_vanishing`,
  `kawamata_shokurov_supportingCartier_basepointFree`.
- Base cases and sharpness witnesses (under standard Lean axioms): `vanishing_baseCase_isAffineHom`,
  `vanishing_baseCase_spec_zero`, `basepointFree_baseCase_isIso`,
  `vanishing_sharpness_degree_zero_spec`, `basepointFree_sharpness_not_nef_projectiveLine`.

## References

- Y. Kawamata, *A generalization of Kodaira–Ramanujam's vanishing theorem*, Math. Ann. **261**
  (1982), 43–46, `doi:10.1007/BF01456407`.
- E. Viehweg, *Vanishing theorems*, J. Reine Angew. Math. **335** (1982), 1–8,
  `doi:10.1515/crll.1982.335.1`.
- Y. Kawamata, *The cone of curves of algebraic varieties*, Ann. of Math. (2) **119** (1984),
  no. 3, 603–633, `doi:10.2307/2007087`.
- V. V. Shokurov, *The nonvanishing theorem*, Izv. Akad. Nauk SSSR Ser. Mat. **49** (1985),
  no. 3, 635–651.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in Math.
  **134**, Cambridge Univ. Press, Cambridge, 1998, `doi:10.1017/CBO9780511662560`.
- R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergeb. Math. Grenzgeb. (3) **48**,
  Springer-Verlag, Berlin, 2004, `doi:10.1007/978-3-642-18808-4`.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace PaperLib.AlgebraicGeometry.Birational.VanishingBasepointFree

noncomputable section

/-! ### Part 1: Canonical Kawamata–Viehweg Vanishing and Basepoint-Free Megatheorem Pillars -/

section Pillars

/-- **Kawamata–Viehweg Vanishing Theorem** (Kawamata 1982, *Math. Ann.* 261, 43–46; Viehweg 1982,
*J. Reine Angew. Math.* 335, 1–8; Kollár–Mori 1998, Theorem 2.70): let $\pi : X \to S$ be a
projective $k$-morphism over a field $k$ of characteristic zero from a klt pair $(X, \Delta)$ to a
Noetherian $k$-scheme $S$, and let $D \in \mathrm{Div}(X)$ be a $\mathbb{Q}$-Cartier Weil divisor
such that $D - (K_X + \Delta)$ is $\pi$-nef and $\pi$-big. Then $R^i \pi_* \mathcal{O}_X(D) = 0$
for every $i > 0$. -/
megatheorem kawamata_viehweg_vanishing (k : Type u) [Field k] [CharZero k]
    {X S : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over S (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsNoetherian S] (π : X ⟶ S) [π.IsOver (Spec (.of k))] [AlgebraicGeometry.IsProjective π]
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ) (D : SchemeWeilDivisor X)
    (hDQ : SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D))
    (hnef : SchemeRealWeilDivisor.IsRelRNef π
      (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)))
    (hbig : SchemeRealWeilDivisor.IsRelRBig π
      (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)))
    {i : ℕ} (hi : 0 < i) :
    IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf D))

/-- **Kawamata–Shokurov Basepoint-Free Theorem** (Kawamata 1984, *Ann. of Math.* 119, 603–633;
Shokurov 1985, *Izv. Akad. Nauk SSSR Ser. Mat.* 49, 635–651; Kollár–Mori 1998, Theorem 3.3): let
$\pi : X \to S$ be a projective $k$-morphism over a field $k$ of characteristic zero from a klt pair
$(X, \Delta)$ to a Noetherian $k$-scheme $S$, let $L$ be a $\pi$-nef Cartier divisor on $X$, and
let $a > 0$ be a real number such that $a L - (K_X + \Delta)$ is $\pi$-nef and $\pi$-big. Then
there exists $m_0 > 0$ such that $m L$ is $\pi$-basepoint-free for every integer $m \ge m_0$. -/
megatheorem kawamata_shokurov_basepointFree (k : Type u) [Field k] [CharZero k]
    {X S : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over S (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsNoetherian S] (π : X ⟶ S) [π.IsOver (Spec (.of k))] [AlgebraicGeometry.IsProjective π]
    (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ) (L : Scheme.CartierDivisor X)
    (hL_nef : SchemeRealWeilDivisor.IsRelRNef π (WeilDivisor.toRealWeilDivisor L.toWeilDivisor))
    {a : ℝ} (ha : 0 < a)
    (hnef : SchemeRealWeilDivisor.IsRelRNef π
      (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
        (WeilDivisor.toRealWeilDivisor K_X + Δ)))
    (hbig : SchemeRealWeilDivisor.IsRelRBig π
      (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
        (WeilDivisor.toRealWeilDivisor K_X + Δ))) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → (m • L).IsRelBasePointFree π

end Pillars

/-! ### Part 2: Standard `@[megatheorem_corollary]` Consequences -/

private lemma isOver_structHom (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    (X ↘ Spec (.of k)).IsOver (Spec (.of k)) := by
  refine ⟨?_⟩
  change (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = X ↘ Spec (.of k)
  simp [Algebra.algebraMap_self]

section Corollaries

variable (k : Type u) [Field k] [CharZero k]

/-- **Standard Relative and Absolute Specializations of Kawamata–Viehweg Vanishing and
Kawamata–Shokurov Basepoint-Freeness**: over a field $k$ of characteristic zero:
1. relative Kawamata–Viehweg vanishing holds whenever $D - (K_X + \Delta)$ is $\pi$-ample, for
   every Cartier divisor $L$, for terminal pairs $(X, \Delta)$, and for canonical varieties
   $(X, 0)$;
2. relative Kawamata–Shokurov basepoint-freeness yields $\pi$-semiampleness (`IsRelSemiample`) and
   specializes to $\pi$-ample differences $a L - (K_X + \Delta)$;
3. both vanishing and basepoint-freeness/semiampleness hold over $S = \mathrm{Spec}\,k$ with
   absolute nefness and bigness. -/
@[megatheorem_corollary]
theorem kawamata_viehweg_and_basepointFree_specializations :
    (∀ {X S : Scheme.{u}} [X.Over (Spec (.of k))] [S.Over (Spec (.of k))]
      [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
      [IsNoetherian S] (π : X ⟶ S) [π.IsOver (Spec (.of k))] [AlgebraicGeometry.IsProjective π],
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (D : SchemeWeilDivisor X),
          SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) →
          SchemeRealWeilDivisor.IsRelRAmple π
            (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          ∀ {i : ℕ}, 0 < i →
            IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf D))) ∧
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (L : Scheme.CartierDivisor X),
          SchemeRealWeilDivisor.IsRelRNef π
            (WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
              (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          SchemeRealWeilDivisor.IsRelRBig π
            (WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
              (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          ∀ {i : ℕ}, 0 < i →
            IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf L.toWeilDivisor))) ∧
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsTerminal k K_X Δ →
        ∀ (D : SchemeWeilDivisor X),
          SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) →
          SchemeRealWeilDivisor.IsRelRNef π
            (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          SchemeRealWeilDivisor.IsRelRBig π
            (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          ∀ {i : ℕ}, 0 < i →
            IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf D))) ∧
      (∀ (K_X : SchemeWeilDivisor X),
        SchemeWeilDivisor.IsCanonical k K_X 0 →
        ∀ (D : SchemeWeilDivisor X),
          SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) →
          SchemeRealWeilDivisor.IsRelRNef π
            (WeilDivisor.toRealWeilDivisor D - WeilDivisor.toRealWeilDivisor K_X) →
          SchemeRealWeilDivisor.IsRelRBig π
            (WeilDivisor.toRealWeilDivisor D - WeilDivisor.toRealWeilDivisor K_X) →
          ∀ {i : ℕ}, 0 < i →
            IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf D))) ∧
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (L : Scheme.CartierDivisor X),
          SchemeRealWeilDivisor.IsRelRNef π (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) →
          ∀ {a : ℝ}, 0 < a →
            SchemeRealWeilDivisor.IsRelRNef π
              (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
                (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
            SchemeRealWeilDivisor.IsRelRBig π
              (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
                (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
            L.IsRelSemiample π) ∧
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (L : Scheme.CartierDivisor X),
          SchemeRealWeilDivisor.IsRelRNef π (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) →
          ∀ {a : ℝ}, 0 < a →
            SchemeRealWeilDivisor.IsRelRAmple π
              (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
                (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
            L.IsRelSemiample π ∧
              ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → (m • L).IsRelBasePointFree π)) ∧
    (∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X]
      [IsNoetherian X] [AlgebraicGeometry.IsProjective (X ↘ Spec (.of k))],
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (D : SchemeWeilDivisor X),
          SchemeRatWeilDivisor.IsQCartier (WeilDivisor.toRatWeilDivisor D) →
          SchemeRealWeilDivisor.IsRNef
            (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          SchemeRealWeilDivisor.IsRBig
            (WeilDivisor.toRealWeilDivisor D - (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
          ∀ {i : ℕ}, 0 < i →
            IsZero (((X ↘ Spec (.of k)).higherDirectImage i).obj (SchemeWeilDivisor.sheaf D))) ∧
      (∀ (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X),
        SchemeWeilDivisor.IsKlt k K_X Δ →
        ∀ (L : Scheme.CartierDivisor X),
          SchemeRealWeilDivisor.IsRNef (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) →
          ∀ {a : ℝ}, 0 < a →
            SchemeRealWeilDivisor.IsRNef
              (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
                (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
            SchemeRealWeilDivisor.IsRBig
              (a • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
                (WeilDivisor.toRealWeilDivisor K_X + Δ)) →
            L.IsRelSemiample (X ↘ Spec (.of k)) ∧
              ∃ m₀ : ℕ, 0 < m₀ ∧
                ∀ m : ℕ, m₀ ≤ m → (m • L).IsRelBasePointFree (X ↘ Spec (.of k)))) := by
  refine ⟨fun π ↦ ⟨fun K_X Δ hklt D hDQ hamp _ hi ↦
      kawamata_viehweg_vanishing k π K_X Δ hklt D hDQ hamp.isRelRNef hamp.isRelRBig hi,
    fun K_X Δ hklt L hnef hbig _ hi ↦ kawamata_viehweg_vanishing k π K_X Δ hklt L.toWeilDivisor
      (SchemeRatWeilDivisor.isQCartier_toRatWeilDivisor_toWeilDivisor L) hnef hbig hi,
    fun K_X Δ hterm D hDQ hnef hbig _ hi ↦
      kawamata_viehweg_vanishing k π K_X Δ (hterm.isKlt k) D hDQ hnef hbig hi,
    fun K_X hcan D hDQ hnef hbig _ hi ↦ kawamata_viehweg_vanishing k π K_X 0
      (hcan.isKlt_of_zero k) D hDQ (by simpa using hnef) (by simpa using hbig) hi,
    fun K_X Δ hklt L hL_nef _ ha hnef hbig ↦ by
      obtain ⟨m₀, hm₀, hbpf⟩ :=
        kawamata_shokurov_basepointFree k π K_X Δ hklt L hL_nef ha hnef hbig
      exact ⟨m₀, hm₀, hbpf m₀ le_rfl⟩,
    fun K_X Δ hklt L hL_nef _ ha hamp ↦ by
      obtain ⟨m₀, hm₀, hbpf⟩ := kawamata_shokurov_basepointFree k π K_X Δ hklt L hL_nef ha
        hamp.isRelRNef hamp.isRelRBig
      exact ⟨⟨m₀, hm₀, hbpf m₀ le_rfl⟩, m₀, hm₀, hbpf⟩⟩,
    fun X _ _ _ _ _ ↦ ⟨fun K_X Δ hklt D hDQ hnef hbig _ hi ↦ by
      have : (X ↘ Spec (.of k)).IsOver (Spec (.of k)) := isOver_structHom k X
      exact kawamata_viehweg_vanishing k (X ↘ Spec (.of k)) K_X Δ hklt D hDQ
        ((SchemeRealWeilDivisor.isRelRNef_over_spec_iff k _).mpr hnef)
        ((SchemeRealWeilDivisor.isRelRBig_over_spec_iff k _).mpr hbig) hi,
    fun K_X Δ hklt L hL_nef _ ha hnef hbig ↦ by
      have : (X ↘ Spec (.of k)).IsOver (Spec (.of k)) := isOver_structHom k X
      obtain ⟨m₀, hm₀, hbpf⟩ := kawamata_shokurov_basepointFree k (X ↘ Spec (.of k)) K_X Δ hklt L
        ((SchemeRealWeilDivisor.isRelRNef_over_spec_iff k _).mpr hL_nef) ha
        ((SchemeRealWeilDivisor.isRelRNef_over_spec_iff k _).mpr hnef)
        ((SchemeRealWeilDivisor.isRelRBig_over_spec_iff k _).mpr hbig)
      exact ⟨⟨m₀, hm₀, hbpf m₀ le_rfl⟩, m₀, hm₀, hbpf⟩⟩⟩

section RelativeCorollaries

variable {X S : Scheme.{u}} [X.Over (Spec (.of k))] [S.Over (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsNoetherian S] (π : X ⟶ S) [π.IsOver (Spec (.of k))] [AlgebraicGeometry.IsProjective π]

/-- **Log Fano Eventual Basepoint-Freeness, Semiampleness, and Higher-Direct-Image Vanishing**:
for a relative klt log Fano morphism $\pi : X \to S$ (meaning $-(K_X + \Delta)$ is $\pi$-ample),
every $\pi$-nef Cartier divisor $L$ is $\pi$-semiample, eventually $\pi$-basepoint-free, and
satisfies $R^i \pi_* \mathcal{O}_X(L) = 0$ for all $i > 0$. -/
@[megatheorem_corollary]
theorem kawamata_shokurov_logFano_basepointFree_and_vanishing (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    (hFano : SchemeRealWeilDivisor.IsRelRAmple π (-(WeilDivisor.toRealWeilDivisor K_X + Δ)))
    (L : Scheme.CartierDivisor X)
    (hL_nef : SchemeRealWeilDivisor.IsRelRNef π (WeilDivisor.toRealWeilDivisor L.toWeilDivisor)) :
    L.IsRelSemiample π ∧
      (∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → (m • L).IsRelBasePointFree π) ∧
      (∀ i : ℕ, 0 < i →
        IsZero ((π.higherDirectImage i).obj (SchemeWeilDivisor.sheaf L.toWeilDivisor))) := by
  have hDiff_amp : SchemeRealWeilDivisor.IsRelRAmple π
      (WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
        (WeilDivisor.toRealWeilDivisor K_X + Δ)) := by
    rw [sub_eq_add_neg]; exact hL_nef.add_isRelRAmple hFano
  have hDiff_amp_one : SchemeRealWeilDivisor.IsRelRAmple π
      ((1 : ℝ) • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
        (WeilDivisor.toRealWeilDivisor K_X + Δ)) := by
    simpa [one_smul] using hDiff_amp
  obtain ⟨m₀, hm₀, hbpf⟩ := kawamata_shokurov_basepointFree k π K_X Δ hklt L hL_nef zero_lt_one
    hDiff_amp_one.isRelRNef hDiff_amp_one.isRelRBig
  exact ⟨⟨m₀, hm₀, hbpf m₀ le_rfl⟩, ⟨m₀, hm₀, hbpf⟩, fun _ hi ↦
    kawamata_viehweg_vanishing k π K_X Δ hklt L.toWeilDivisor
      (SchemeRatWeilDivisor.isQCartier_toRatWeilDivisor_toWeilDivisor L)
      hDiff_amp.isRelRNef hDiff_amp.isRelRBig hi⟩

/-- **Supporting Cartier Divisor Basepoint-Freeness**: if $L$ is a $\pi$-nef Cartier divisor
satisfying $[L] = m(v H + u(K_X + \Delta))$ with $m, u, v \in \mathbb{N}_{>0}$ and $H$ $\pi$-ample
on a klt pair $(X, \Delta)$, then $L$ is $\pi$-semiample and eventually $\pi$-basepoint-free. -/
@[megatheorem_corollary]
theorem kawamata_shokurov_supportingCartier_basepointFree (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hklt : SchemeWeilDivisor.IsKlt k K_X Δ)
    {H : SchemeRealWeilDivisor X} (hH : SchemeRealWeilDivisor.IsRelRAmple π H)
    {L : Scheme.CartierDivisor X}
    (hL_nef : SchemeRealWeilDivisor.IsRelRNef π (WeilDivisor.toRealWeilDivisor L.toWeilDivisor))
    {m u v : ℕ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v)
    (hL_eq : WeilDivisor.toRealWeilDivisor L.toWeilDivisor =
      (m : ℝ) • ((v : ℝ) • H + (u : ℝ) • (WeilDivisor.toRealWeilDivisor K_X + Δ))) :
    L.IsRelSemiample π ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m₁ : ℕ, m₀ ≤ m₁ → (m₁ • L).IsRelBasePointFree π := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have ha_pos : (0 : ℝ) < ((m : ℝ) * (u : ℝ))⁻¹ := inv_pos.mpr (mul_pos hm_pos hu_pos)
  have hDiff : ((m : ℝ) * (u : ℝ))⁻¹ • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
      (WeilDivisor.toRealWeilDivisor K_X + Δ) = ((v : ℝ) / (u : ℝ)) • H := by
    rw [hL_eq, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
    have h1 : ((m : ℝ) * (u : ℝ))⁻¹ * ((m : ℝ) * (v : ℝ)) = (v : ℝ) / (u : ℝ) := by
      field_simp [hm_pos.ne', hu_pos.ne']
    have h2 : ((m : ℝ) * (u : ℝ))⁻¹ * ((m : ℝ) * (u : ℝ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hm_pos.ne' hu_pos.ne')
    rw [h1, h2, one_smul, add_sub_cancel_right]
  have hAmp : SchemeRealWeilDivisor.IsRelRAmple π
      (((m : ℝ) * (u : ℝ))⁻¹ • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
        (WeilDivisor.toRealWeilDivisor K_X + Δ)) := by
    rw [hDiff]; exact hH.smul (div_pos hv_pos hu_pos)
  obtain ⟨m₀, hm₀, hbpf⟩ := kawamata_shokurov_basepointFree k π K_X Δ hklt L hL_nef ha_pos
    hAmp.isRelRNef hAmp.isRelRBig
  exact ⟨⟨m₀, hm₀, hbpf m₀ le_rfl⟩, m₀, hm₀, hbpf⟩

end RelativeCorollaries

end Corollaries

/-! ### Part 3: Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

private lemma coheight_le_one_spec_field (k : Type u) [Field k] (y : Spec (.of k)) :
    Order.coheight y ≤ 1 := by
  have hmax : IsMax y := fun z _ ↦ le_of_eq (Subsingleton.elim z y)
  have h0 : Order.coheight y = 0 := Order.coheight_eq_zero.mpr hmax
  simp [h0]

/-- **Base Case (under standard Lean axioms) for Higher-Direct-Image Vanishing**: along any affine
morphism
$\pi : X \to S$ (in particular any isomorphism or $\mathrm{id}_{\mathrm{Spec}\,k}$), every
quasi-coherent $\mathcal{O}_X$-module $M$ has $R^i \pi_* M = 0$ for all $i > 0$. -/
theorem vanishing_baseCase_isAffineHom {X S : Scheme.{u}} (π : X ⟶ S) [IsAffineHom π]
    (M : X.Modules) [M.IsQuasicoherent] {i : ℕ} (hi : 0 < i) :
    IsZero ((π.higherDirectImage i).obj M) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact π.isZero_higherDirectImage_succ_of_isAffineHom M q

/-- **Base Case (under standard Lean axioms) for `SchemeWeilDivisor.sheaf 0` on
  $\mathrm{Spec}\,k$**:
all positive
higher direct images of $\mathcal{O}_{\mathrm{Spec}\,k}(0)$ vanish unconditionally. -/
theorem vanishing_baseCase_spec_zero (k : Type u) [Field k] {i : ℕ} (hi : 0 < i) :
    IsZero ((Scheme.Hom.higherDirectImage (𝟙 (Spec (.of k))) i).obj
      (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (Spec (.of k))))) := by
  have e : SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (Spec (.of k))) ≅
      (InvertibleSheaf.trivial (Spec (.of k))).obj :=
    SchemeWeilDivisor.sheafZeroIsoTrivial (coheight_le_one_spec_field k)
  have h0 : IsZero ((Scheme.Hom.higherDirectImage (𝟙 (Spec (.of k))) i).obj
      (InvertibleSheaf.trivial (Spec (.of k))).obj) :=
    vanishing_baseCase_isAffineHom (𝟙 (Spec (.of k))) _ hi
  exact h0.of_iso ((Scheme.Hom.higherDirectImage (𝟙 (Spec (.of k))) i).mapIso e)

/-- **Base Case (under standard Lean axioms) for Relative Basepoint-Freeness**: along any
  isomorphism
$\pi : X \to S$,
every Cartier divisor $L$ satisfies `(m • L).IsRelBasePointFree π` for all $m \ge 1$ and
`L.IsRelSemiample π` unconditionally. -/
theorem basepointFree_baseCase_isIso {X S : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ S) [IsIso π] (L : Scheme.CartierDivisor X) :
    L.IsRelSemiample π ∧ ∀ m : ℕ, 1 ≤ m → (m • L).IsRelBasePointFree π :=
  ⟨Scheme.CartierDivisor.IsRelSemiample.of_isIso π L,
    fun m _ ↦ Scheme.CartierDivisor.IsRelBasePointFree.of_isIso π (m • L)⟩

/-- **Sharpness (under standard Lean axioms) of $i > 0$ in Kawamata–Viehweg Vanishing**: at $i = 0$,
the zeroth
higher direct image of $\mathcal{O}_{\mathrm{Spec}\,k}(0)$ along $\mathrm{id}_{\mathrm{Spec}\,k}$
is not zero because $\Gamma(\mathrm{Spec}\,k, \mathcal{O}) \simeq k$ is nontrivial. -/
theorem vanishing_sharpness_degree_zero_spec (k : Type u) [Field k] :
    ¬ IsZero ((Scheme.Hom.higherDirectImage (𝟙 (Spec (.of k))) 0).obj
      (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (Spec (.of k))))) := by
  intro hz
  let S := Spec (.of k)
  let M := SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor S)
  have h0 : IsZero ((Scheme.Modules.pushforward (𝟙 S)).obj M) :=
    hz.of_iso ((Scheme.Hom.higherDirectImageZeroIso (𝟙 S)).symm.app M)
  have hM : IsZero M :=
    h0.of_iso ((Scheme.Modules.pushforwardId S).app M).symm
  have hTriv : IsZero (InvertibleSheaf.trivial S).obj :=
    hM.of_iso (SchemeWeilDivisor.sheafZeroIsoTrivial (coheight_le_one_spec_field k)).symm
  let U : S.Modules := SheafOfModules.unit S.ringCatSheaf
  have hUnit : IsZero U :=
    hTriv.of_iso (InvertibleSheaf.trivialObjIsoUnit S).symm
  have hid0 : (𝟙 U : U ⟶ U) = 0 := hUnit.eq_of_src _ _
  have h10_ring : (1 : Γ(S, ⊤)) = 0 := by
    have h := congrArg (fun f : U ⟶ U ↦ f.app (⊤ : S.Opens) (1 : Γ(S, ⊤))) hid0
    rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h
    exact h
  have h10 : (1 : k) = 0 := by
    let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    have h := congrArg e h10_ring
    simpa only [map_one, map_zero] using h
  exact one_ne_zero h10

private lemma residueDegree_projectiveLineInfinity (k : Type u) [Field k] :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 := by
    rw [projectiveLineCodimOneEquivPlace_infinity]; exact TauCeti.Place.degree_infty k
  have h3 := projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
  omega

/-- **Sharpness (under standard Lean axioms) of the Nef Hypothesis in
`kawamata_shokurov_basepointFree`**: on
$\pi : \mathbb{P}^1_{\mathbb{Q}} \to \mathrm{Spec}\,\mathbb{Q}$, the pair
$(\mathbb{P}^1_{\mathbb{Q}}, 0)$ is klt and the Cartier divisor $L = -[\infty]$ satisfies that
$1 \cdot L - (K_{\mathbb{P}^1_{\mathbb{Q}}} + 0)$ is $\pi$-$\mathbb{R}$-ample (hence $\pi$-nef and
$\pi$-big), yet $L$ fails relative nefness (`¬ IsRelRNef`) and `m • L` fails relative
basepoint-freeness (`¬ (m • L).IsRelBasePointFree π`) for every integer $m \ge 1$. -/
theorem basepointFree_sharpness_not_nef_projectiveLine :
    ∃ L : Scheme.CartierDivisor (projectiveLine ℚ),
      SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) 0 ∧
      SchemeRealWeilDivisor.IsRelRAmple (projectiveLine ℚ ↘ Spec (.of ℚ))
        ((1 : ℝ) • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
          (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0)) ∧
      ¬ SchemeRealWeilDivisor.IsRelRNef (projectiveLine ℚ ↘ Spec (.of ℚ))
        (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) ∧
      ∀ m : ℕ, 1 ≤ m → ¬ (m • L).IsRelBasePointFree (projectiveLine ℚ ↘ Spec (.of ℚ)) := by
  let X := projectiveLine ℚ
  let S := Spec (.of ℚ)
  let π : X ⟶ S := X ↘ S
  let p : CodimensionOnePoint X := projectiveLineInfinityCodimOne ℚ
  have : IsRegular X := IsRegular.of_smooth π
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_isRegular (WeilDivisor.ofPoint p)
  let C : Scheme.CartierDivisor X := hP.cartierDivisorOfIsNormalScheme
  have hC_weil : C.toWeilDivisor = WeilDivisor.ofPoint p :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  let L : Scheme.CartierDivisor X := -C
  have hL_weil : L.toWeilDivisor = -WeilDivisor.ofPoint p := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply (-C), map_neg,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, hC_weil]
  have hres : (projectiveLine ℚ ↘ Spec (.of ℚ)).residueDegree p.1 = 1 :=
    residueDegree_projectiveLineInfinity ℚ
  have hdegC : C.toLineBundleClass.eulerDegree ℚ = 1 := by
    rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := ℚ)
      (Scheme.IsCurveOver.coheight_le_one (k := ℚ)) C,
      Scheme.CartierDivisor.relativeDegree_apply, hC_weil,
      SchemeWeilDivisor.relativeDegree_ofPoint, hres]
    norm_num
  have hC_cls : C.toLineBundleClass = LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) := by
    apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
    have _ : ∀ y : CodimensionOnePoint (projectiveLine ℚ),
        IsDiscreteValuationRing ((projectiveLine ℚ).presheaf.stalk (y : projectiveLine ℚ)) :=
      isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine ℚ) ℚ
    have _ : Fact (∀ y : projectiveLine ℚ, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := ℚ)⟩
    simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
      hdegC, LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]
  have hC_ample : SchemeRealWeilDivisor.IsRAmple (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) :=
    SchemeRealWeilDivisor.isRAmple_of_isAmple <| by
      rw [hC_cls]; exact projectiveLine.isAmple_twistingSheaf_one ℚ
  have hDiff : (1 : ℝ) • WeilDivisor.toRealWeilDivisor L.toWeilDivisor -
      (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) =
      WeilDivisor.toRealWeilDivisor C.toWeilDivisor := by
    rw [one_smul, add_zero, hL_weil, hC_weil, projectiveLineCanonicalDivisor_def,
      map_neg, map_zsmul]
    change -WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint p) -
        (-2 : ℤ) • WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint p) =
      WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint p)
    ext x; simp; ring
  have hNotNef : ¬ SchemeRealWeilDivisor.IsRelRNef π
      (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) := by
    rw [SchemeRealWeilDivisor.isRelRNef_over_spec_iff]
    intro hNef
    let H := (Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))).choose
    have hH_cls : H.toLineBundleClass = LineBundleClass.mk
        (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
          inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) :=
      (Scheme.CartierDivisor.toLineBundleClass_surjective _).choose_spec
    have hdiff0 : (C - H).toLineBundleClass = 1 := by
      rw [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
        Scheme.CartierDivisor.toLineBundleClass_neg, hC_cls, hH_cls, mul_inv_cancel]
    obtain ⟨g, hg⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp hdiff0
    have hweil : C.toWeilDivisor - H.toWeilDivisor =
        (WeilDivisor.OrderSystem.ofScheme (projectiveLine ℚ)).principalDivisor
          (Additive.ofMul g) := by
      rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g),
        toMul_ofMul, hg, ← Scheme.CartierDivisor.toWeilDivisorHom_apply C,
        ← Scheme.CartierDivisor.toWeilDivisorHom_apply H,
        ← Scheme.CartierDivisor.toWeilDivisorHom_apply (C - H), map_sub]
    have hEqv : SchemeRealWeilDivisor.IsRLinearEquiv
        (WeilDivisor.toRealWeilDivisor C.toWeilDivisor) projectiveLineRatHyperplane := by
      rw [SchemeRealWeilDivisor.isRLinearEquiv_iff,
        show projectiveLineRatHyperplane = WeilDivisor.toRealWeilDivisor H.toWeilDivisor from rfl,
        ← map_sub, hweil]
      exact Submodule.subset_span ⟨Additive.ofMul g, rfl⟩
    have hNegEqv : SchemeRealWeilDivisor.IsRLinearEquiv
        (WeilDivisor.toRealWeilDivisor L.toWeilDivisor) (-projectiveLineRatHyperplane) := by
      have hLC : WeilDivisor.toRealWeilDivisor L.toWeilDivisor =
          -WeilDivisor.toRealWeilDivisor C.toWeilDivisor := by
        rw [hL_weil, hC_weil, map_neg]
      rw [hLC]
      simpa using hEqv.smul (-1 : ℝ)
    exact not_isRNef_neg_projectiveLineRatHyperplane (hNegEqv.isRNef_iff.mp hNef)
  refine ⟨L, (isTerminal_projectiveLine ℚ).isKlt ℚ,
    hDiff ▸ (SchemeRealWeilDivisor.isRelRAmple_over_spec_iff ℚ _).mpr hC_ample, hNotNef,
    fun m hm hBPF ↦ ?_⟩
  rw [Scheme.CartierDivisor.isRelBasePointFree_iff] at hBPF
  let M : X.Modules := (m • L).toInvertibleSheaf.obj
  have hM_iso : M ≅ SchemeWeilDivisor.sheaf (m • L).toWeilDivisor :=
    (eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj (m • L))) ≪≫
      (m • L).sheafIsoToWeilDivisor (Scheme.IsCurveOver.coheight_le_one (k := ℚ))
  have hmL_weil : (m • L).toWeilDivisor = (-(m : ℤ)) • WeilDivisor.ofPoint p := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply (m • L), map_nsmul,
      Scheme.CartierDivisor.toWeilDivisorHom_apply L, hL_weil, smul_neg, ← natCast_zsmul, neg_smul]
  have hSubTop : Subsingleton Γ(M, ⊤) := by
    have hbot : divisorGlobalSections ℚ ((-(m : ℤ)) • WeilDivisor.ofPoint p) = ⊥ :=
      divisorGlobalSections_zsmul_ofPoint_infinity_eq_bot_of_neg ℚ (by omega)
    have hSubDiv : Subsingleton (divisorGlobalSections ℚ (m • L).toWeilDivisor) := by
      rw [hmL_weil, hbot]; infer_instance
    let e₁ := divisorGlobalSectionsEquivSections ℚ (m • L).toWeilDivisor
    let e₂ := Equiv.ofBijective _
      (ConcreteCategory.bijective_of_isIso
        ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).map hM_iso.hom))
    exact (e₂.trans e₁.toEquiv.symm).subsingleton
  let N : S.Modules := (Scheme.Modules.pushforward π).obj M
  have hZeroN : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    ext V x
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      have hV_top : V = ⊤ := eq_top_iff.mpr fun s _ ↦ Subsingleton.elim v₀.1 s ▸ v₀.2
      subst hV_top
      exact @Subsingleton.elim Γ(M, ⊤) hSubTop _ _
    · have hV_bot : V = ⊥ := eq_bot_iff.mpr fun s hs ↦ (hV ⟨⟨s, hs⟩⟩).elim
      subst hV_bot
      change x = 0
      have h10 : (1 : Γ(S, ⊥)) = 0 := Subsingleton.elim 1 0
      calc
        x = (1 : Γ(S, ⊥)) • x := (one_smul _ x).symm
        _ = (0 : Γ(S, ⊥)) • x := by rw [h10]
        _ = 0 := zero_smul _ x
  have : (Scheme.Modules.pullback π).IsLeftAdjoint :=
    ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction π⟩⟩
  have hZeroPB : IsZero ((Scheme.Modules.pullback π).obj N) :=
    (Scheme.Modules.pullback π).map_isZero hZeroN
  let εM := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M
  have hε0 : εM = 0 := hZeroPB.eq_of_src εM 0
  have hidM : (𝟙 M : M ⟶ M) = 0 :=
    (cancel_epi εM).mp (by simp [hε0])
  obtain ⟨U, tU, hU⟩ := Scheme.Modules.exists_mem_trivialization M (genericPoint X)
  let coord := Scheme.Modules.trivializationCoordinate M tU (𝟙 U)
  have hZeroU : ∀ s : Γ(M, U), s = 0 := fun s ↦ by
    have h := congrArg (fun f : M ⟶ M ↦ f.app U s) hidM
    rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h
    exact h
  have h10_U : (1 : Γ(X, U)) = 0 := by
    have h := hZeroU (coord.symm 1)
    have h' := congrArg coord h
    simpa [map_zero] using h'
  have h10_stalk : (1 : X.presheaf.stalk (genericPoint X)) = 0 := by
    have h := congrArg (X.presheaf.germ U (genericPoint X) hU) h10_U
    simpa only [map_one, map_zero] using h
  exact one_ne_zero h10_stalk

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.Birational.VanishingBasepointFree
