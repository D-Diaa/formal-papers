module

public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import PaperLib.AlgebraicGeometry.K3Surface.Severi

import TauCeti.Geometry.Hodge.TensorProduct.Polarization

/-!
# Noether–Lefschetz Discriminants and Period-Domain Heegner Loci

This module develops Noether–Lefschetz discriminants on canonical `LinearMap.BilinForm` carriers
and period-domain Heegner loci on `TauCeti.Hodge.PeriodDomain`:

1. **Noether–Lefschetz discriminant, Hodge-index positivity, and congruence law**:
   `LinearMap.BilinForm.noetherLefschetzDisc B h β`, the scaled projection norm identity
   $B(\pi_h(\beta), \pi_h(\beta)) = -B(h, h)\Delta_B(h, \beta)$, shift/scaling/reflection
   invariance, Hodge-index nonnegativity, rank-two linear independence, modulo-$4d$ congruences,
   and `[Nontrivial]` witnesses on `polarizedRankTwoForm d`.
2. **Period-domain Noether–Lefschetz loci and weight-`2` witnesses**:
   `TauCeti.Hodge.PeriodDomain.noetherLefschetzLocus` with Hodge $(1, 1)$ characterization and
   arithmetic equivariance, together with concrete `[Nontrivial]` witnesses on
   `weightTwoTensorPoint`.

## Main declarations

* `LinearMap.BilinForm.noetherLefschetzDisc`,
  `LinearMap.BilinForm.norm_primitiveProjection_eq_neg_mul_noetherLefschetzDisc`,
  `LinearMap.BilinForm.noetherLefschetzDisc_add_smul_self`,
  `LinearMap.BilinForm.noetherLefschetzDisc_nodalReflection`,
  `LinearMap.BilinForm.HasHodgeIndexAt.noetherLefschetzDisc_nonneg`,
  `LinearMap.BilinForm.HasHodgeIndexAt.noetherLefschetzDisc_eq_zero_iff`,
  `LinearMap.BilinForm.HasHodgeIndexAt.linearIndependent_pair_iff_noetherLefschetzDisc_pos`,
  `LinearMap.BilinForm.noetherLefschetzDisc_modEq_sq`.
* `TauCeti.Hodge.PeriodDomain.noetherLefschetzLocus`,
  `TauCeti.Hodge.PeriodDomain.mem_noetherLefschetzLocus_iff_mem_piece`,
  `TauCeti.Hodge.PeriodDomain.smul_mem_noetherLefschetzLocus_iff`,
  `TauCeti.Hodge.weightTwoTensorPoint`.
-/

@[expose] public section

open Module TauCeti
open scoped TensorProduct

/-! ### 1. Noether–Lefschetz discriminant, Hodge-index positivity, and congruence law -/

namespace LinearMap.BilinForm

section General

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **Noether–Lefschetz discriminant**
$\Delta_B(h, \beta) := B(h, \beta)^2 - B(h, h) B(\beta, \beta)$ of $\beta \in L$ relative to
$h \in L$ under an $R$-bilinear form $B$. -/
def noetherLefschetzDisc (B : LinearMap.BilinForm R L) (h β : L) : R :=
  B h β ^ 2 - B h h * B β β

/-- Definitional expansion of the Noether–Lefschetz discriminant $\Delta_B(h, \beta)$. -/
theorem noetherLefschetzDisc_def (B : LinearMap.BilinForm R L) (h β : L) :
    B.noetherLefschetzDisc h β = B h β ^ 2 - B h h * B β β := rfl

/-- The Noether–Lefschetz discriminant vanishes when the right argument is `0`. -/
@[simp, grind =] theorem noetherLefschetzDisc_zero_right (B : LinearMap.BilinForm R L) (h : L) :
    B.noetherLefschetzDisc h 0 = 0 := by simp [noetherLefschetzDisc_def]

/-- The Noether–Lefschetz discriminant vanishes when the left argument is `0`. -/
@[simp, grind =] theorem noetherLefschetzDisc_zero_left (B : LinearMap.BilinForm R L) (β : L) :
    B.noetherLefschetzDisc 0 β = 0 := by simp [noetherLefschetzDisc_def]

/-- The Noether–Lefschetz discriminant of any class `h` relative to itself is `0`. -/
@[simp, grind =] theorem noetherLefschetzDisc_self (B : LinearMap.BilinForm R L) (h : L) :
    B.noetherLefschetzDisc h h = 0 := by rw [noetherLefschetzDisc_def]; ring

/-- The Noether–Lefschetz discriminant is invariant under negating the right argument. -/
@[simp, grind =] theorem noetherLefschetzDisc_neg_right (B : LinearMap.BilinForm R L) (h β : L) :
    B.noetherLefschetzDisc h (-β) = B.noetherLefschetzDisc h β := by
  simp only [noetherLefschetzDisc_def, map_neg, LinearMap.neg_apply]; ring

/-- The Noether–Lefschetz discriminant is invariant under negating the left argument. -/
@[simp, grind =] theorem noetherLefschetzDisc_neg_left (B : LinearMap.BilinForm R L) (h β : L) :
    B.noetherLefschetzDisc (-h) β = B.noetherLefschetzDisc h β := by
  simp only [noetherLefschetzDisc_def, map_neg, LinearMap.neg_apply]; ring

/-- Scaling the right argument by `c` scales the Noether–Lefschetz discriminant by `c ^ 2`. -/
@[simp, grind =] theorem noetherLefschetzDisc_smul_right (B : LinearMap.BilinForm R L)
    (c : R) (h β : L) :
    B.noetherLefschetzDisc h (c • β) = c ^ 2 * B.noetherLefschetzDisc h β := by
  simp only [noetherLefschetzDisc_def, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Scaling the left argument by `c` scales the Noether–Lefschetz discriminant by `c ^ 2`. -/
@[simp, grind =] theorem noetherLefschetzDisc_smul_left (B : LinearMap.BilinForm R L)
    (c : R) (h β : L) :
    B.noetherLefschetzDisc (c • h) β = c ^ 2 * B.noetherLefschetzDisc h β := by
  simp only [noetherLefschetzDisc_def, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- The Noether–Lefschetz discriminant is invariant under transporting `B` along `e`. -/
@[simp, grind =] theorem noetherLefschetzDisc_congr {L' : Type*} [AddCommGroup L'] [Module R L']
    (e : L ≃ₗ[R] L') (B : LinearMap.BilinForm R L) (h β : L) :
    (B.congr e).noetherLefschetzDisc (e h) (e β) = B.noetherLefschetzDisc h β := by
  simp [noetherLefschetzDisc_def]

/-- For symmetric `B`, $\Delta_B(h, \beta) = \Delta_B(\beta, h)$. -/
theorem IsSymm.noetherLefschetzDisc_comm {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    (h β : L) : B.noetherLefschetzDisc h β = B.noetherLefschetzDisc β h := by
  rw [noetherLefschetzDisc_def, noetherLefschetzDisc_def, hB.eq h β, mul_comm (B h h) (B β β)]

/-- **Primitive-projection norm identity**: for symmetric `B`,
$B(\pi_h(\beta), \pi_h(\beta)) = -B(h, h)\,\Delta_B(h, \beta)$. -/
theorem norm_primitiveProjection_eq_neg_mul_noetherLefschetzDisc
    {B : LinearMap.BilinForm R L} (hB : B.IsSymm) (h β : L) :
    B (B.primitiveProjection h β) (B.primitiveProjection h β) =
      -B h h * B.noetherLefschetzDisc h β := by
  rw [B.norm_primitiveProjection_eq hB h β, noetherLefschetzDisc_def]; ring

/-- **Polarization-shift invariance**: for symmetric `B`, $\Delta_B(h, \beta + c \cdot h) =
\Delta_B(h, \beta)$. -/
@[simp, grind =] theorem noetherLefschetzDisc_add_smul_self {B : LinearMap.BilinForm R L}
    (hB : B.IsSymm) (h β : L) (c : R) :
    B.noetherLefschetzDisc h (β + c • h) = B.noetherLefschetzDisc h β := by
  simp only [noetherLefschetzDisc_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.eq β h]; ring

/-- **Picard–Lefschetz Weyl invariance**: for symmetric `B` and any nodal `(-2)`-root
$\delta \in h^\perp$, $\Delta_B(h, s_\delta(\beta)) = \Delta_B(h, \beta)$. -/
theorem noetherLefschetzDisc_nodalReflection {B : LinearMap.BilinForm R L} (hB : B.IsSymm)
    {h δ : L} (hδ : B.IsNodalRoot δ) (hδh : δ ∈ B.primitiveSubmodule h) (β : L) :
    B.noetherLefschetzDisc h (B.nodalReflection δ hδ β) = B.noetherLefschetzDisc h β := by
  have hfix := B.nodalReflection_eq_self_of_apply_eq_zero hδ (mem_primitiveSubmodule_iff.mp hδh)
  have hp1 : B h (B.nodalReflection δ hδ β) = B h β := by
    conv_lhs => rw [← hfix]
    exact B.map_nodalReflection hB hδ h β
  rw [noetherLefschetzDisc_def, noetherLefschetzDisc_def, hp1, B.map_nodalReflection hB hδ β β]

end General

section StrictlyOrderedRing

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup L] [Module R L]

/-- **Hodge-index nonnegativity**: over a strictly ordered commutative ring, if symmetric `B`
satisfies `B.HasHodgeIndexAt h`, then $\Delta_B(h, \beta) \ge 0$ for every $\beta \in L$. -/
theorem HasHodgeIndexAt.noetherLefschetzDisc_nonneg {B : LinearMap.BilinForm R L} {h : L}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (β : L) :
    0 ≤ B.noetherLefschetzDisc h β := by
  have hle := hH.mul_le_sq hB β; rw [noetherLefschetzDisc_def]; linarith

/-- Under `B.HasHodgeIndexAt h` and symmetry of `B`,
$\Delta_B(h, \beta) = 0 \iff \pi_h(\beta) = 0$. -/
theorem HasHodgeIndexAt.noetherLefschetzDisc_eq_zero_iff {B : LinearMap.BilinForm R L} {h : L}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (β : L) :
    B.noetherLefschetzDisc h β = 0 ↔ B.primitiveProjection h β = 0 := by
  rw [noetherLefschetzDisc_def, sub_eq_zero, eq_comm, hH.mul_eq_sq_iff hB β]

/-- Collinearity criterion: under `B.HasHodgeIndexAt h` and symmetry of `B`,
$\Delta_B(h, \beta) = 0 \iff B(h, h)\cdot \beta = B(h, \beta)\cdot h$. -/
theorem HasHodgeIndexAt.noetherLefschetzDisc_eq_zero_iff_smul_eq {B : LinearMap.BilinForm R L}
    {h : L} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (β : L) :
    B.noetherLefschetzDisc h β = 0 ↔ B h h • β = B h β • h := by
  rw [hH.noetherLefschetzDisc_eq_zero_iff hB β, B.primitiveProjection_eq_zero_iff]

/-- **Rank-two linear independence criterion**: on an `R`-torsion-free module `L` over a strictly
ordered commutative ring `R`, under `B.HasHodgeIndexAt h` and symmetry of `B`, the pair `(h, β)` is
`R`-linearly independent if and only if $0 < \Delta_B(h, \beta)$. -/
theorem HasHodgeIndexAt.linearIndependent_pair_iff_noetherLefschetzDisc_pos
    [Module.IsTorsionFree R L] {B : LinearMap.BilinForm R L} {h : L}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (β : L) :
    LinearIndependent R ![h, β] ↔ 0 < B.noetherLefschetzDisc h β := by
  have hh0 : h ≠ 0 := by rintro rfl; exact hH.self_pos.ne' (by simp)
  refine ⟨fun hli ↦ lt_of_le_of_ne (hH.noetherLefschetzDisc_nonneg hB β) fun heq ↦ ?_,
    fun hpos ↦ Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  · have hsmul := (hH.noetherLefschetzDisc_eq_zero_iff_smul_eq hB β).mp heq.symm
    have hrel := linearIndependent_iff'.mp hli Finset.univ
      (fun i ↦ if i = 0 then -B h β else B h h) (by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, one_ne_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul, hsmul, neg_add_cancel])
    exact hH.self_pos.ne' (by simpa using hrel 1 (Finset.mem_univ 1))
  · rw [Fin.sum_univ_two] at hg
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hg
    have hp : g 0 * B h h + g 1 * B h β = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (B h) hg
    have hproj_ne : B.primitiveProjection h β ≠ 0 := fun hz ↦
      hpos.ne' ((hH.noetherLefschetzDisc_eq_zero_iff hB β).mpr hz)
    have hpi : g 1 • B.primitiveProjection h β = 0 := by
      rw [B.primitiveProjection_apply]
      calc g 1 • (B h h • β - B h β • h)
          = B h h • (g 0 • h + g 1 • β) - (g 0 * B h h + g 1 * B h β) • h := by module
        _ = 0 := by rw [hg, hp, smul_zero, zero_smul, sub_zero]
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hpi).resolve_right hproj_ne
    have hg0h : g 0 • h = 0 := by simpa [hg1] using hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg0h).resolve_right hh0
    intro i; fin_cases i <;> assumption

end StrictlyOrderedRing

section IntCongruence

variable {L : Type*} [AddCommGroup L]

/-- Over $\mathbb{Z}$, if $B(h, h) = 2 d$ and $B(\beta, \beta) = 2 k$, then
$\Delta_B(h, \beta) = B(h, \beta)^2 - 4 d k$. -/
theorem noetherLefschetzDisc_of_two_mul (B : LinearMap.BilinForm ℤ L) {h β : L} {d k : ℤ}
    (hh : B h h = 2 * d) (hβ : B β β = 2 * k) :
    B.noetherLefschetzDisc h β = B h β ^ 2 - 4 * d * k := by
  rw [noetherLefschetzDisc_def, hh, hβ]; ring

/-- **Modulo-$4 d$ quadratic-residue congruence**: if $B(h, h) = 2 d$ and $B(\beta, \beta) = 2 k$,
then $\Delta_B(h, \beta) \equiv B(h, \beta)^2 \pmod{4 d}$. -/
theorem noetherLefschetzDisc_modEq_sq (B : LinearMap.BilinForm ℤ L) {h β : L} {d k : ℤ}
    (hh : B h h = 2 * d) (hβ : B β β = 2 * k) :
    B.noetherLefschetzDisc h β ≡ B h β ^ 2 [ZMOD 4 * d] := by
  rw [B.noetherLefschetzDisc_of_two_mul hh hβ, Int.modEq_iff_dvd]; exact ⟨k, by ring⟩

/-- For any nodal $(-2)$-root $\delta \in L$ and $B(h, h) = 2 d$,
$\Delta_B(h, \delta) = B(h, \delta)^2 + 4 d$. -/
theorem noetherLefschetzDisc_of_isNodalRoot (B : LinearMap.BilinForm ℤ L) {h δ : L} {d : ℤ}
    (hh : B h h = 2 * d) (hδ : B.IsNodalRoot δ) :
    B.noetherLefschetzDisc h δ = B h δ ^ 2 + 4 * d := by
  rw [noetherLefschetzDisc_def, hh, hδ.apply_self]; ring

/-- For any isotropic class $e \in L$ ($B(e, e) = 0$), $\Delta_B(h, e) = B(h, e)^2$. -/
theorem noetherLefschetzDisc_of_isotropic (B : LinearMap.BilinForm ℤ L) {h e : L}
    (he : B e e = 0) : B.noetherLefschetzDisc h e = B h e ^ 2 := by
  rw [noetherLefschetzDisc_def, he, mul_zero, sub_zero]

/-- On the model rank-`2` form `polarizedRankTwoForm d`, $\Delta((1, 0), u) = 4 d\, u_2^2$. -/
@[simp, grind =] theorem noetherLefschetzDisc_polarizedRankTwoForm (d : ℤ) (u : ℤ × ℤ) :
    (polarizedRankTwoForm d).noetherLefschetzDisc (1, 0) u = 4 * d * u.2 ^ 2 := by
  rw [noetherLefschetzDisc_def]; simp only [polarizedRankTwoForm_apply]; ring

/-- Non-vacuity and non-tautology witnesses on $\mathbb{Z} \times \mathbb{Z}$ (`1 ≤ d`):
$\beta = (0, 1)$ has $\Delta > 0$ and is independent with $(1, 0)$, whereas $\beta = (2, 0)$
has $\Delta = 0$ and is linearly dependent with $(1, 0)$. -/
theorem exists_pos_and_zero_noetherLefschetzDisc_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (∃ β : ℤ × ℤ, 0 < (polarizedRankTwoForm d).noetherLefschetzDisc (1, 0) β ∧
        LinearIndependent ℤ ![(1, 0), β]) ∧
      (∃ β : ℤ × ℤ, β ≠ 0 ∧ (polarizedRankTwoForm d).noetherLefschetzDisc (1, 0) β = 0 ∧
        ¬ LinearIndependent ℤ ![(1, 0), β]) := by
  have hH := hasHodgeIndexAt_polarizedRankTwoForm hd
  have hS := isSymm_polarizedRankTwoForm d
  refine ⟨⟨(0, 1), by simp; omega, ?_⟩, ⟨(2, 0), by decide, by simp, ?_⟩⟩
  · rw [hH.linearIndependent_pair_iff_noetherLefschetzDisc_pos hS]; simp; omega
  · rw [hH.linearIndependent_pair_iff_noetherLefschetzDisc_pos hS]; simp

end IntCongruence

end LinearMap.BilinForm

/-! ### 2. Period-domain Noether–Lefschetz loci and weight-`2` witnesses -/

namespace TauCeti.Hodge

namespace PeriodDomain

section NoetherLefschetzLocus

universe u v

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}

/-- The **Noether–Lefschetz (Heegner) locus** $\mathrm{NL}(v)$ of $v \in V$ inside the weight-$2$
period domain `PeriodDomain.Point hℂ 2 Qint htype`, defined by $\iota_{\mathbb{C}}(v) \in F^1 D$. -/
def noetherLefschetzLocus (hℂ : IsBaseChange ℂ ιℂ) (Qint : LinearMap.BilinForm ℤ V)
    (htype : HodgeType) (v : V) : Set (PeriodDomain.Point hℂ 2 Qint htype) :=
  {D | ιℂ v ∈ D.hs.F 1}

/-- Definitional set-builder description of `noetherLefschetzLocus hℂ Qint htype v`. -/
theorem noetherLefschetzLocus_def (hℂ : IsBaseChange ℂ ιℂ) (Qint : LinearMap.BilinForm ℤ V)
    (htype : HodgeType) (v : V) :
    noetherLefschetzLocus hℂ Qint htype v = {D | ιℂ v ∈ D.hs.F 1} := rfl

/-- Membership in `noetherLefschetzLocus hℂ Qint htype v` is equivalent to `ιℂ v ∈ D.hs.F 1`. -/
@[simp, grind =] theorem mem_noetherLefschetzLocus_iff {hℂ : IsBaseChange ℂ ιℂ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType} {v : V}
    {D : PeriodDomain.Point hℂ 2 Qint htype} :
    D ∈ noetherLefschetzLocus hℂ Qint htype v ↔ ιℂ v ∈ D.hs.F 1 := Iff.rfl

/-- **Hodge $(1, 1)$-type criterion**: $D \in \mathrm{NL}(v) \iff \iota_{\mathbb{C}}(v) \in
H^{1,1}(D)$ (`D.hs.piece 1`). -/
theorem mem_noetherLefschetzLocus_iff_mem_piece {hℂ : IsBaseChange ℂ ιℂ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType} {v : V}
    {D : PeriodDomain.Point hℂ 2 Qint htype} :
    D ∈ noetherLefschetzLocus hℂ Qint htype v ↔ ιℂ v ∈ D.hs.piece 1 := by
  rw [mem_noetherLefschetzLocus_iff,
    D.hs.mem_piece_iff_of_conj_eq 1 (latticeConjugation_toEquiv_ι hℂ v),
    show (2 : ℤ) - 1 = 1 by ring, and_self]

/-- The Noether–Lefschetz locus of `0` is the entire period domain `Set.univ`. -/
@[simp, grind =] theorem noetherLefschetzLocus_zero (hℂ : IsBaseChange ℂ ιℂ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) :
    noetherLefschetzLocus hℂ Qint htype 0 = Set.univ := by ext D; simp

/-- Negating the integral class `v` leaves `noetherLefschetzLocus` unchanged. -/
@[simp, grind =] theorem noetherLefschetzLocus_neg (hℂ : IsBaseChange ℂ ιℂ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) (v : V) :
    noetherLefschetzLocus hℂ Qint htype (-v) = noetherLefschetzLocus hℂ Qint htype v := by
  ext D; simp

/-- Linear-combination closure: $D \in \mathrm{NL}(v) \cap \mathrm{NL}(w) \implies
D \in \mathrm{NL}(a \cdot v + b \cdot w)$. -/
theorem mem_noetherLefschetzLocus_linear_combination {hℂ : IsBaseChange ℂ ιℂ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType} {v w : V}
    {D : PeriodDomain.Point hℂ 2 Qint htype}
    (hv : D ∈ noetherLefschetzLocus hℂ Qint htype v)
    (hw : D ∈ noetherLefschetzLocus hℂ Qint htype w) (a b : ℤ) :
    D ∈ noetherLefschetzLocus hℂ Qint htype (a • v + b • w) := by
  rw [mem_noetherLefschetzLocus_iff, map_add, map_zsmul, map_zsmul]
  exact (D.hs.F 1).add_mem (Submodule.smul_of_tower_mem (D.hs.F 1) a hv)
    (Submodule.smul_of_tower_mem (D.hs.F 1) b hw)

/-- **Arithmetic isometry equivariance**: for every $g \in \mathrm{O}(V, Q_{\mathrm{int}})$,
$g \cdot D \in \mathrm{NL}(g v) \iff D \in \mathrm{NL}(v)$. -/
theorem smul_mem_noetherLefschetzLocus_iff {hℂ : IsBaseChange ℂ ιℂ}
    {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    (g : LinearMap.BilinForm.isometryGroup Qint) (v : V)
    (D : PeriodDomain.Point hℂ 2 Qint htype) :
    g • D ∈ noetherLefschetzLocus hℂ Qint htype ((g : V ≃ₗ[ℤ] V) v) ↔
      D ∈ noetherLefschetzLocus hℂ Qint htype v := by
  have himg : ιℂ ((g : V ≃ₗ[ℤ] V) v) =
      integralMapToComplex hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap (ιℂ v) :=
    (integralMapToComplex_apply_ι hℂ ιℂ (g : V ≃ₗ[ℤ] V).toLinearMap v).symm
  rw [mem_noetherLefschetzLocus_iff, mem_noetherLefschetzLocus_iff, Point.smul_hs_F, himg,
    Submodule.mem_map]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hv ↦ ⟨ιℂ v, hv, rfl⟩⟩
  rwa [← integralMapToComplex_injective hℂ hℂ (g : V ≃ₗ[ℤ] V).injective heq]

end NoetherLefschetzLocus

end PeriodDomain

section WeightTwoPeriodWitnesses

/-- Rank-$4$ free `ℤ`-lattice $\mathbb{Z}^2 \otimes_{\mathbb{Z}} \mathbb{Z}^2$ underlying the
concrete weight-$2$ tensor-square Hodge witness. -/
abbrev WeightTwoTensorLattice : Type :=
  StandardWeightOne.Lattice (Fin 1) ⊗[ℤ] StandardWeightOne.Lattice (Fin 1)

/-- `WeightTwoTensorLattice` is free over `ℤ`. -/
noncomputable scoped instance instFreeWeightTwoTensorLattice :
    Module.Free ℤ WeightTwoTensorLattice :=
  Module.Free.of_basis ((Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)).tensorProduct
    (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)))

/-- `WeightTwoTensorLattice` is finitely generated over `ℤ`. -/
noncomputable scoped instance instFiniteWeightTwoTensorLattice :
    Module.Finite ℤ WeightTwoTensorLattice :=
  Module.Finite.of_basis ((Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)).tensorProduct
    (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)))

/-- `WeightTwoTensorLattice` is a nontrivial carrier. -/
scoped instance instNontrivialWeightTwoTensorLattice : Nontrivial WeightTwoTensorLattice :=
  let b := (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)).tensorProduct (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1))
  ⟨0, b (.inl 0, .inl 0), (b.ne_zero (.inl 0, .inl 0)).symm⟩

/-- Polarized pure Hodge structure of weight `2` on `WeightTwoTensorLattice` with Hodge numbers
$(1, 2, 1)$, constructed as the tensor square of `StandardWeightOne.hodgeStructure (Fin 1)`. -/
noncomputable def weightTwoTensorHS :
    HodgeStructure
      (isBaseChange_tensorLatticeMap
        (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
        (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))) 2 :=
  (StandardWeightOne.hodgeStructure (Fin 1)).tensorProduct
    (StandardWeightOne.hodgeStructure (Fin 1))

/-- Symmetric integral bilinear form on `WeightTwoTensorLattice` given by the tensor square of
`StandardWeightOne.riemannForm (Fin 1)`. -/
noncomputable def weightTwoTensorForm : LinearMap.BilinForm ℤ WeightTwoTensorLattice :=
  (StandardWeightOne.riemannForm (Fin 1)).tmul (StandardWeightOne.riemannForm (Fin 1))

/-- Concrete weight-`2` period-domain point on `WeightTwoTensorLattice` polarized by
`weightTwoTensorForm`. -/
noncomputable def weightTwoTensorPoint :
    PeriodDomain.Point
      (isBaseChange_tensorLatticeMap
        (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
        (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))
      2 weightTwoTensorForm weightTwoTensorHS.hodgeType where
  hs := weightTwoTensorHS
  htype_weight := HodgeStructureOn.hodgeType_weight _
  pol := by
    have hp := (StandardWeightOne.polarization (Fin 1)).isPolarization.tensorProduct
      (StandardWeightOne.polarization (Fin 1)).isPolarization
    rwa [StandardWeightOne.polarization_Qint] at hp
  hodge_numbers p := by rw [HodgeStructureOn.hodgeType_h]

private abbrev stdBasisInl : StandardWeightOne.Lattice (Fin 1) := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

private abbrev stdBasisInr : StandardWeightOne.Lattice (Fin 1) := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private noncomputable def stdZPlus : StandardWeightOne.ComplexSpace (Fin 1) :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -Complex.I)

private noncomputable def stdZMinus : StandardWeightOne.ComplexSpace (Fin 1) :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ Complex.I)

private lemma stdZPlus_mem_piece_one :
    stdZPlus ∈ (StandardWeightOne.hodgeStructure (Fin 1)).piece 1 := by
  rw [StandardWeightOne.hodgeStructure_piece_one, Module.End.mem_eigenspace_iff]
  ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0] <;>
    simp [stdZPlus, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma stdZMinus_mem_piece_zero :
    stdZMinus ∈ (StandardWeightOne.hodgeStructure (Fin 1)).piece 0 := by
  rw [StandardWeightOne.hodgeStructure_piece_zero, Module.End.mem_eigenspace_iff]
  ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0] <;>
    simp [stdZMinus, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma stdZPlus_eq :
    stdZPlus = StandardWeightOne.latticeToComplex (Fin 1) stdBasisInl -
      Complex.I • StandardWeightOne.latticeToComplex (Fin 1) stdBasisInr := by
  ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0] <;>
    simp [stdZPlus, stdBasisInl, stdBasisInr]

private lemma stdZMinus_eq :
    stdZMinus = StandardWeightOne.latticeToComplex (Fin 1) stdBasisInl +
      Complex.I • StandardWeightOne.latticeToComplex (Fin 1) stdBasisInr := by
  ext i; rcases i with i | i <;> rw [Subsingleton.elim i 0] <;>
    simp [stdZMinus, stdBasisInl, stdBasisInr]

/-- Nonzero $(1, 1)$-type integral lattice vector $e_0 \otimes e_0 + e_1 \otimes e_1$ in
`WeightTwoTensorLattice`. -/
def weightTwoAlgebraicCycleVec : WeightTwoTensorLattice :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) ⊗ₜ[ℤ] Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) +
    Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) ⊗ₜ[ℤ] Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Nonzero transcendental integral lattice vector $e_0 \otimes e_0 - e_1 \otimes e_1$ in
`WeightTwoTensorLattice`. -/
def weightTwoTranscendentalVec : WeightTwoTensorLattice :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) ⊗ₜ[ℤ] Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) -
    Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) ⊗ₜ[ℤ] Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Positive Noether–Lefschetz witness: `weightTwoTensorPoint` lies in the Noether–Lefschetz locus
of `weightTwoAlgebraicCycleVec`. -/
theorem weightTwoTensorPoint_mem_noetherLefschetzLocus_algebraic :
    weightTwoTensorPoint ∈
      PeriodDomain.noetherLefschetzLocus
        (isBaseChange_tensorLatticeMap
          (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
          (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))
        weightTwoTensorForm weightTwoTensorHS.hodgeType weightTwoAlgebraicCycleVec := by
  rw [PeriodDomain.mem_noetherLefschetzLocus_iff]
  have hm1 : stdZPlus ⊗ₜ[ℂ] stdZMinus ∈ weightTwoTensorPoint.hs.piece 1 := by
    change stdZPlus ⊗ₜ[ℂ] stdZMinus ∈
      ((StandardWeightOne.hodgeStructure (Fin 1)).tensorProduct
        (StandardWeightOne.hodgeStructure (Fin 1))).piece (1 + 0)
    rw [HodgeStructure.tensorProduct_piece]
    exact HodgeStructureOn.tmul_mem_tensorProduct _ _
      stdZPlus_mem_piece_one stdZMinus_mem_piece_zero
  have hm2 : stdZMinus ⊗ₜ[ℂ] stdZPlus ∈ weightTwoTensorPoint.hs.piece 1 := by
    change stdZMinus ⊗ₜ[ℂ] stdZPlus ∈
      ((StandardWeightOne.hodgeStructure (Fin 1)).tensorProduct
        (StandardWeightOne.hodgeStructure (Fin 1))).piece (0 + 1)
    rw [HodgeStructure.tensorProduct_piece]
    exact HodgeStructureOn.tmul_mem_tensorProduct _ _
      stdZMinus_mem_piece_zero stdZPlus_mem_piece_one
  have hsum : ((2 : ℂ)⁻¹) • (stdZPlus ⊗ₜ[ℂ] stdZMinus + stdZMinus ⊗ₜ[ℂ] stdZPlus) =
      tensorLatticeMap (StandardWeightOne.latticeToComplex (Fin 1))
        (StandardWeightOne.latticeToComplex (Fin 1)) weightTwoAlgebraicCycleVec := by
    rw [weightTwoAlgebraicCycleVec, map_add, tensorLatticeMap_tmul, tensorLatticeMap_tmul,
      stdZPlus_eq, stdZMinus_eq]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add,
      smul_smul, Complex.I_mul_I]
    module
  rw [← hsum]
  exact weightTwoTensorPoint.hs.piece_le_F 1
    ((weightTwoTensorPoint.hs.piece 1).smul_mem (2 : ℂ)⁻¹
      ((weightTwoTensorPoint.hs.piece 1).add_mem hm1 hm2))

/-- Negative Noether–Lefschetz witness: `weightTwoTensorPoint` does not lie in the
Noether–Lefschetz locus of `weightTwoTranscendentalVec`. -/
theorem weightTwoTensorPoint_notMem_noetherLefschetzLocus_transcendental :
    weightTwoTensorPoint ∉
      PeriodDomain.noetherLefschetzLocus
        (isBaseChange_tensorLatticeMap
          (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
          (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))
        weightTwoTensorForm weightTwoTensorHS.hodgeType weightTwoTranscendentalVec := by
  rw [PeriodDomain.mem_noetherLefschetzLocus_iff]
  intro hmem
  have hm0 : stdZMinus ⊗ₜ[ℂ] stdZMinus ∈ weightTwoTensorPoint.hs.piece 0 := by
    change stdZMinus ⊗ₜ[ℂ] stdZMinus ∈
      ((StandardWeightOne.hodgeStructure (Fin 1)).tensorProduct
        (StandardWeightOne.hodgeStructure (Fin 1))).piece (0 + 0)
    rw [HodgeStructure.tensorProduct_piece]
    exact HodgeStructureOn.tmul_mem_tensorProduct _ _
      stdZMinus_mem_piece_zero stdZMinus_mem_piece_zero
  have hm2 : stdZPlus ⊗ₜ[ℂ] stdZPlus ∈ weightTwoTensorPoint.hs.F 1 :=
    weightTwoTensorPoint.hs.F_antitone (by decide : (1 : ℤ) ≤ 2)
      (weightTwoTensorPoint.hs.piece_le_F 2 (by
        change stdZPlus ⊗ₜ[ℂ] stdZPlus ∈
          ((StandardWeightOne.hodgeStructure (Fin 1)).tensorProduct
            (StandardWeightOne.hodgeStructure (Fin 1))).piece (1 + 1)
        rw [HodgeStructure.tensorProduct_piece]
        exact HodgeStructureOn.tmul_mem_tensorProduct _ _
          stdZPlus_mem_piece_one stdZPlus_mem_piece_one))
  have hsum : (2 : ℂ) • tensorLatticeMap (StandardWeightOne.latticeToComplex (Fin 1))
        (StandardWeightOne.latticeToComplex (Fin 1)) weightTwoTranscendentalVec -
      stdZPlus ⊗ₜ[ℂ] stdZPlus = stdZMinus ⊗ₜ[ℂ] stdZMinus := by
    rw [weightTwoTranscendentalVec, map_sub, tensorLatticeMap_tmul, tensorLatticeMap_tmul,
      stdZPlus_eq, stdZMinus_eq]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add,
      smul_smul, Complex.I_mul_I]
    module
  have h0_in_F1 : stdZMinus ⊗ₜ[ℂ] stdZMinus ∈ weightTwoTensorPoint.hs.F 1 := by
    rw [← hsum]
    exact (weightTwoTensorPoint.hs.F 1).sub_mem
      ((weightTwoTensorPoint.hs.F 1).smul_mem 2 hmem) hm2
  have hproj0 :=
    weightTwoTensorPoint.hs.proj_eq_zero_of_mem_F_of_lt h0_in_F1 (by decide : (0 : ℤ) < 1)
  rw [weightTwoTensorPoint.hs.proj_apply_of_mem hm0] at hproj0
  have hnz : stdZMinus ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 (.inl 0); simp [stdZMinus] at h1
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hnz
  have h1 : TensorProduct.lid ℂ ℂ (TensorProduct.map φ φ (stdZMinus ⊗ₜ[ℂ] stdZMinus)) = 1 := by
    simp [hφ]
  rw [hproj0, map_zero, map_zero] at h1; exact zero_ne_one h1

/-- `weightTwoAlgebraicCycleVec` is nonzero in `WeightTwoTensorLattice`. -/
theorem weightTwoAlgebraicCycleVec_ne_zero : weightTwoAlgebraicCycleVec ≠ 0 := fun h0 ↦ by
  have hc := congrArg (tensorLatticeMap (StandardWeightOne.latticeToComplex (Fin 1))
    (StandardWeightOne.latticeToComplex (Fin 1))) h0
  rw [map_zero, weightTwoAlgebraicCycleVec, map_add, tensorLatticeMap_tmul,
    tensorLatticeMap_tmul] at hc
  let π₀ : StandardWeightOne.ComplexSpace (Fin 1) →ₗ[ℂ] ℂ := LinearMap.proj (.inl 0)
  have hev := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map π₀ π₀) hc
  simp [π₀] at hev

/-- Non-vacuity and non-tautology witness for `PeriodDomain.noetherLefschetzLocus` on the
nontrivial rank-`4` lattice `WeightTwoTensorLattice`. -/
theorem exists_mem_and_notMem_noetherLefschetzLocus_weightTwoTensorPoint :
    (∃ v : WeightTwoTensorLattice, v ≠ 0 ∧ weightTwoTensorPoint ∈
        PeriodDomain.noetherLefschetzLocus
          (isBaseChange_tensorLatticeMap
            (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
            (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))
          weightTwoTensorForm weightTwoTensorHS.hodgeType v) ∧
      (∃ w : WeightTwoTensorLattice, weightTwoTensorPoint ∉
        PeriodDomain.noetherLefschetzLocus
          (isBaseChange_tensorLatticeMap
            (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1))
            (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)))
          weightTwoTensorForm weightTwoTensorHS.hodgeType w) :=
  ⟨⟨weightTwoAlgebraicCycleVec, weightTwoAlgebraicCycleVec_ne_zero,
      weightTwoTensorPoint_mem_noetherLefschetzLocus_algebraic⟩,
    ⟨weightTwoTranscendentalVec, weightTwoTensorPoint_notMem_noetherLefschetzLocus_transcendental⟩⟩

end WeightTwoPeriodWitnesses

end TauCeti.Hodge
