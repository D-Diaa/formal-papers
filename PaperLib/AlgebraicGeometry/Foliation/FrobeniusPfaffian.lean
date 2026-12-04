module

public import PaperLib.AlgebraicGeometry.Foliation.BottConnection
public import PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Algebraic Frobenius–Pfaffian Integrability and Closed `1`-Form Pencils

Building on `PaperLib.AlgebraicGeometry.Foliation.BottConnection` and
`PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior`, this module establishes the Frobenius
integrability criterion for split tangent subbundles and the closed `1`-form pencil theorem:

1. **Algebraic Frobenius–Pfaffian integrability criterion**: given a split `A`-basis
   `b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]`, we identify the conormal submodule of the
   complementary derivation submodule `F` spanned by `b.coord (Sum.inr a)` with the `A`-span of
   `b (Sum.inl i)` and prove the three-way `List.TFAE` equivalence among Lie involutivity of `F`,
   differential-ideal closure `extDeriv k A ω ∈ wedgeOneSubmodule (conormalSubmodule F)` for all
   `ω ∈ conormalSubmodule F`, and vanishing of `extDeriv k A (b (Sum.inl i)) * pluckerForm b` for
   all `i : Fin c`, contrasted with the non-integrable contact `1`-form `d X₂ - X₀ d X₁` on
   `MvPolynomial (Fin 3) ℚ`.
2. **Integrable `1`-form kernels and closed pencils over fields**: we show that any `1`-form `ω`
   satisfying `extDeriv k A ω = ι θ * ι ω` (in particular, any closed `1`-form) has involutive
   kernel `kerForm ω` (hence an algebraic foliation over integral domains), and prove that two
   closed linearly dependent `1`-forms `ω₁, ω₂` (`ω₁ ≠ 0`) over a field extension `K / k` satisfy
   `ω₂ = g • ω₁` for a unique `g : K` with `ι(D k K g) * ι ω₁ = 0` and `v g = 0` along
   `kerForm ω₁`, and `g ∉ k` whenever `ω₁, ω₂` are `k`-linearly independent.

## Main declarations

* `KaehlerDifferential.pluckerForm`: Plücker exterior product of the first `c` basis `1`-forms of
  `b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]`.
* `KaehlerDifferential.conormalSubmodule_span_dual_inr`: identification of the conormal submodule
  of the `Sum.inr` dual derivation span with the `Sum.inl` basis `1`-form span.
* `KaehlerDifferential.frobeniusPfaffian_tfae`: three-way Frobenius–Pfaffian equivalence (`TFAE`).
* `KaehlerDifferential.kerForm`: kernel submodule `{v : Derivation k A A | ⟨ω, v⟩ = 0}` of a
  Kähler `1`-form `ω`.
* `KaehlerDifferential.isInvolutive_kerForm_of_extDeriv_eq_ι_mul_ι`,
  `KaehlerDifferential.isAlgebraicFoliation_kerForm_of_extDeriv_eq_ι_mul_ι`: integrability and
  algebraic foliation property of `kerForm ω` under `dω = ι θ ∧ ι ω`.
* `KaehlerDifferential.existsUnique_smul_of_ι_mul_ι_eq_zero`: unique `K`-proportionality of
  wedge-dependent `1`-forms over fields.
* `KaehlerDifferential.existsUnique_closed_pencil_ratio`: combined closed-pencil proportionality,
  closedness, and first-integral theorem over field extensions.
-/

public section

namespace KaehlerDifferential

/-! ### Algebraic Frobenius–Pfaffian integrability criterion -/

section FrobeniusPfaffian

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {c r : ℕ} (b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k])

/-- Lexicographically ordered reindexing of `b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]`. -/
private noncomputable def lexBasis : Module.Basis (Fin c ⊕ₗ Fin r) A Ω[A⁄k] :=
  b.reindex toLex

private def inlLexEmb (c r : ℕ) : Fin c ↪ Fin c ⊕ₗ Fin r :=
  ⟨fun i ↦ toLex (Sum.inl i), toLex.injective.comp Sum.inl_injective⟩

private def inlLexFinset (c r : ℕ) : Finset (Fin c ⊕ₗ Fin r) :=
  Finset.univ.map (inlLexEmb c r)

/-- Plücker decomposable `c`-form `ι(b (Sum.inl 0)) * ⋯ * ι(b (Sum.inl (c - 1)))` in
`ExteriorAlgebra A Ω[A⁄k]` associated to `b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]`. -/
noncomputable def pluckerForm : ExteriorAlgebra A Ω[A⁄k] :=
  (List.ofFn fun i : Fin c ↦ ExteriorAlgebra.ι A (b (Sum.inl i))).prod

/-- Definitional unfolding of `KaehlerDifferential.pluckerForm`. -/
theorem pluckerForm_def :
    pluckerForm b = (List.ofFn fun i : Fin c ↦ ExteriorAlgebra.ι A (b (Sum.inl i))).prod := by
  rfl

private lemma pluckerForm_eq_lexBasis_exteriorAlgebra :
    pluckerForm b = (lexBasis b).ExteriorAlgebra (inlLexFinset c r) := by
  have hmono : StrictMonoOn (inlLexEmb c r) (Finset.univ : Finset (Fin c)) :=
    fun _ _ _ _ hij ↦ Sum.Lex.inl_lt_inl_iff.mpr hij
  rw [(lexBasis b).exteriorAlgebra_eq_prod_map_sort, inlLexFinset, ← hmono.map_finsetSort,
    Fin.sort_univ, List.map_map, List.map_map, pluckerForm]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [lexBasis, inlLexEmb]

/-- Wedging any basis conormal generator `b (Sum.inl i)` with `pluckerForm b` vanishes. -/
@[simp, grind =]
theorem ι_inl_mul_pluckerForm (i : Fin c) :
    ExteriorAlgebra.ι A (b (Sum.inl i)) * pluckerForm b = 0 := by
  have hi : toLex (Sum.inl i) ∈ inlLexFinset c r := by
    simp [inlLexFinset, inlLexEmb]
  have hb : b (Sum.inl i) = lexBasis b (toLex (Sum.inl i)) := by
    simp [lexBasis]
  rw [hb, pluckerForm_eq_lexBasis_exteriorAlgebra, TauCeti.ExteriorAlgebra.ι_mul_basis,
    ite_eq_left hi]

/-- For a split basis `b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]`, the conormal submodule of the
`A`-submodule `F` spanned by the dual derivations `b.coord (Sum.inr a)` (`a : Fin r`) is the
`A`-span of the first `c` basis `1`-forms `b (Sum.inl i)` (`i : Fin c`). -/
theorem conormalSubmodule_span_dual_inr :
    conormalSubmodule
        (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))) =
      Submodule.span A (Set.range fun i : Fin c ↦ b (Sum.inl i)) := by
  ext ω
  rw [mem_conormalSubmodule_iff]
  constructor
  · intro h
    rw [← b.sum_repr ω, Fintype.sum_sum_type]
    have hinr : ∑ a : Fin r, b.repr ω (Sum.inr a) • b (Sum.inr a) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hv : linearMapEquivDerivation k A (b.coord (Sum.inr a)) ∈
          Submodule.span A (Set.range fun a : Fin r ↦
            linearMapEquivDerivation k A (b.coord (Sum.inr a))) :=
        Submodule.subset_span ⟨a, rfl⟩
      have ha : b.repr ω (Sum.inr a) = 0 := by
        have hval := h hv
        change ((linearMapEquivDerivation k A).symm
          (linearMapEquivDerivation k A (b.coord (Sum.inr a)))) ω = 0 at hval
        rwa [LinearEquiv.symm_apply_apply, Module.Basis.coord_apply] at hval
      rw [ha, zero_smul]
    rw [hinr, add_zero]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hω v hv
    refine Submodule.span_induction (fun u hu ↦ ?_)
      (by
        have hz : (0 : Derivation k A A).liftKaehlerDifferential = 0 :=
          (linearMapEquivDerivation k A).symm.map_zero
        rw [hz, LinearMap.zero_apply])
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by
        change ((linearMapEquivDerivation k A).symm (u₁ + u₂)) ω = 0
        rw [map_add, LinearMap.add_apply]
        exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))
      (fun s u _ hu ↦ by
        change ((linearMapEquivDerivation k A).symm (s • u)) ω = 0
        rw [LinearEquiv.map_smul, LinearMap.smul_apply]
        exact (congrArg (s • ·) hu).trans (smul_zero s)) hv
    obtain ⟨a, rfl⟩ := hu
    change ((linearMapEquivDerivation k A).symm
      (linearMapEquivDerivation k A (b.coord (Sum.inr a)))) ω = 0
    rw [LinearEquiv.symm_apply_apply]
    refine Submodule.span_induction (fun x hx ↦ ?_) (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun s x _ hx ↦ by rw [map_smul, hx, smul_zero]) hω
    obtain ⟨i, rfl⟩ := hx
    simp [Module.Basis.coord_apply, Module.Basis.repr_self]

private lemma mem_span_dual_inr_iff {u : Derivation k A A} :
    u ∈ Submodule.span A (Set.range fun a : Fin r ↦
        linearMapEquivDerivation k A (b.coord (Sum.inr a))) ↔
      ∀ i : Fin c, u.liftKaehlerDifferential (b (Sum.inl i)) = 0 := by
  constructor
  · intro hu i
    exact mem_conormalSubmodule_iff.mp
      (conormalSubmodule_span_dual_inr b ▸ Submodule.subset_span ⟨i, rfl⟩) hu
  · intro hu
    have hu_eq : u = ∑ a : Fin r, u.liftKaehlerDifferential (b (Sum.inr a)) •
        linearMapEquivDerivation k A (b.coord (Sum.inr a)) := by
      apply (linearMapEquivDerivation k A).symm.injective
      change u.liftKaehlerDifferential = _
      rw [map_sum]
      refine b.ext fun idx ↦ ?_
      simp only [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      rcases idx with i | a
      · rw [hu i]
        simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · rw [Finset.sum_eq_single a]
        · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
        · intro a' _ ha'
          simp [Module.Basis.coord_apply, Module.Basis.repr_self, ha'.symm]
        · simp
    rw [hu_eq]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private def inrPairEmb (c r : ℕ) :
    {p : Fin r × Fin r // p.1 < p.2} ↪ Set.powersetCard (Fin c ⊕ₗ Fin r) 2 where
  toFun p := ⟨{toLex (Sum.inr p.1.1), toLex (Sum.inr p.1.2)},
    Finset.card_pair (fun h ↦ p.2.ne (Sum.inr_injective (toLex.injective h)))⟩
  inj' p q hpq := by
    have hset : ({toLex (Sum.inr p.1.1), toLex (Sum.inr p.1.2)} : Finset (Fin c ⊕ₗ Fin r)) =
        {toLex (Sum.inr q.1.1), toLex (Sum.inr q.1.2)} := congrArg Subtype.val hpq
    have hp1 : toLex (Sum.inr p.1.1 : Fin c ⊕ Fin r) ∈
        ({toLex (Sum.inr q.1.1), toLex (Sum.inr q.1.2)} : Finset (Fin c ⊕ₗ Fin r)) :=
      hset ▸ Finset.mem_insert_self _ _
    have hp2 : toLex (Sum.inr p.1.2 : Fin c ⊕ Fin r) ∈
        ({toLex (Sum.inr q.1.1), toLex (Sum.inr q.1.2)} : Finset (Fin c ⊕ₗ Fin r)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hq1 : toLex (Sum.inr q.1.1 : Fin c ⊕ Fin r) ∈
        ({toLex (Sum.inr p.1.1), toLex (Sum.inr p.1.2)} : Finset (Fin c ⊕ₗ Fin r)) :=
      hset.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq,
      Sum.inr.injEq] at hp1 hp2 hq1
    apply Subtype.ext
    ext <;> omega

private lemma two_form_eq_conormal_add_inr_sum {ξ : ExteriorAlgebra A Ω[A⁄k]}
    (hξ : ξ ∈ ⋀[A]^2 Ω[A⁄k]) :
    ∃ ζ ∈ wedgeOneSubmodule
        (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a))))),
      ∃ coeff : {p : Fin r × Fin r // p.1 < p.2} → A,
        ξ = ζ + ∑ p : {p : Fin r × Fin r // p.1 < p.2},
          coeff p • (ExteriorAlgebra.ι A (b (Sum.inr p.1.1)) *
            ExteriorAlgebra.ι A (b (Sum.inr p.1.2))) := by
  let lb := lexBasis b
  let B2 := lb.exteriorPower 2
  let rξ := B2.repr ⟨ξ, hξ⟩
  have hsum := B2.sum_repr ⟨ξ, hξ⟩
  have hξ_eq : ξ = ∑ s : Set.powersetCard (Fin c ⊕ₗ Fin r) 2, rξ s • lb.ExteriorAlgebra s.1 := by
    have hval := congrArg (fun u : ⋀[A]^2 Ω[A⁄k] ↦ (u : ExteriorAlgebra A Ω[A⁄k])) hsum.symm
    rw [Submodule.coe_sum] at hval
    refine hval.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [SetLike.val_smul, ExteriorAlgebra.basis_eq_coe_basis]
  let fInr := inrPairEmb c r
  let S_inr : Finset (Set.powersetCard (Fin c ⊕ₗ Fin r) 2) := Finset.univ.map fInr
  let S_con : Finset (Set.powersetCard (Fin c ⊕ₗ Fin r) 2) := Finset.univ \ S_inr
  refine ⟨∑ s ∈ S_con, rξ s • lb.ExteriorAlgebra s.1, ?_, fun p ↦ rξ (fInr p), ?_⟩
  · refine sum_mem fun s hs ↦ ?_
    have hnot : s ∉ S_inr := (Finset.mem_sdiff.mp hs).2
    obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp s.2
    have hex_inl : ∃ i : Fin c, toLex (Sum.inl i) ∈ s.1 := by
      by_contra hall
      push Not at hall
      rcases hx : ofLex u with i | a₁
      · exact hall i (hsuv ▸ Finset.mem_insert_self u {v} |> fun h ↦ by simpa [← hx] using h)
      · rcases hy : ofLex v with j | a₂
        · exact hall j (hsuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) |>
            fun h ↦ by simpa [← hy] using h)
        · have hu_eq : u = toLex (Sum.inr a₁) := by simp [← hx]
          have hv_eq : v = toLex (Sum.inr a₂) := by simp [← hy]
          have ha_ne : a₁ ≠ a₂ := fun h ↦ huv (by rw [hu_eq, hv_eq, h])
          rcases lt_or_gt_of_ne ha_ne with hlt | hgt
          · apply hnot
            simp only [S_inr, Finset.mem_map, Finset.mem_univ, true_and]
            refine ⟨⟨(a₁, a₂), hlt⟩, Subtype.ext ?_⟩
            change ({toLex (Sum.inr a₁), toLex (Sum.inr a₂)} : Finset (Fin c ⊕ₗ Fin r)) = s.1
            rw [hsuv, hu_eq, hv_eq]
          · apply hnot
            simp only [S_inr, Finset.mem_map, Finset.mem_univ, true_and]
            refine ⟨⟨(a₂, a₁), hgt⟩, Subtype.ext ?_⟩
            change ({toLex (Sum.inr a₂), toLex (Sum.inr a₁)} : Finset (Fin c ⊕ₗ Fin r)) = s.1
            rw [hsuv, hu_eq, hv_eq, Finset.pair_comm]
    obtain ⟨i, hi⟩ := hex_inl
    have hprod := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase lb (toLex (Sum.inl i))
      s.1 hi
    have hcard1 : (s.1.erase (toLex (Sum.inl i))).card = 1 := by
      have := Finset.card_erase_of_mem hi
      rw [s.2] at this
      exact this
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    have h1 : lb.ExteriorAlgebra {toLex (Sum.inl i)} *
        lb.ExteriorAlgebra (s.1.erase (toLex (Sum.inl i))) =
        ExteriorAlgebra.ι A (b (Sum.inl i)) * ExteriorAlgebra.ι A (lb q) := by
      rw [hq, TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton]
      simp [lb, lexBasis]
    have hprod' := h1.symm.trans hprod
    have hmem_i : b (Sum.inl i) ∈ conormalSubmodule
        (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))) := by
      rw [conormalSubmodule_span_dual_inr]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hw : ExteriorAlgebra.ι A (b (Sum.inl i)) * ExteriorAlgebra.ι A (lb q) ∈
        wedgeOneSubmodule (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a))))) :=
      ι_mul_ι_mem_wedgeOneSubmodule hmem_i (lb q)
    rcases Int.units_eq_one_or
        (TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl i)) s.1) with hs1 | hs1
    · rw [hs1, one_smul] at hprod'
      rw [← hprod']
      exact Submodule.smul_mem _ _ hw
    · have hneg : lb.ExteriorAlgebra s.1 =
          -(ExteriorAlgebra.ι A (b (Sum.inl i)) * ExteriorAlgebra.ι A (lb q)) := by
        rw [hs1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at hprod'
        exact neg_eq_iff_eq_neg.mp hprod'.symm
      rw [hneg]
      exact Submodule.smul_mem _ _ (neg_mem hw)
  · have hsplit := (Finset.sum_sdiff (s₁ := S_inr) (s₂ := Finset.univ)
      (f := fun s ↦ rξ s • lb.ExteriorAlgebra s.1) (Finset.subset_univ S_inr)).symm
    rw [hξ_eq, hsplit]
    congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    have hlt : toLex (Sum.inr p.1.1 : Fin c ⊕ Fin r) < toLex (Sum.inr p.1.2) :=
      Sum.Lex.inr_lt_inr_iff.mpr p.2
    exact (TauCeti.ExteriorAlgebra.basis_pair lb hlt).trans (by simp [lb, lexBasis])

private lemma mul_pluckerForm_eq_zero_of_mem_wedgeOneSubmodule_conormal
    {ζ : ExteriorAlgebra A Ω[A⁄k]}
    (hζ : ζ ∈ wedgeOneSubmodule
      (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
        linearMapEquivDerivation k A (b.coord (Sum.inr a)))))) :
    ζ * pluckerForm b = 0 := by
  rw [mem_wedgeOneSubmodule_iff] at hζ
  refine Submodule.span_induction (fun x hx ↦ ?_) (zero_mul _)
    (fun x y _ _ hx hy ↦ by rw [add_mul, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [smul_mul_assoc, hx, smul_zero]) hζ
  obtain ⟨η, hη, θ, rfl⟩ := hx
  rw [conormalSubmodule_span_dual_inr] at hη
  have hswap : ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ +
      ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A η = 0 :=
    ExteriorAlgebra.ι_add_mul_swap η θ
  have hneg : ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ =
      -(ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A η) := eq_neg_of_add_eq_zero_left hswap
  have hηP : ExteriorAlgebra.ι A η * pluckerForm b = 0 := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add, add_mul, h₁, h₂, add_zero])
      (fun a y _ hy ↦ by rw [map_smul, smul_mul_assoc, hy, smul_zero]) hη
    obtain ⟨i, rfl⟩ := hy
    exact ι_inl_mul_pluckerForm b i
  rw [hneg, neg_mul, mul_assoc, hηP, mul_zero, neg_zero]

private lemma ι_inr_mul_ι_inr_mul_pluckerForm {a₁ a₂ : Fin r} (ha : a₁ < a₂) :
    ExteriorAlgebra.ι A (b (Sum.inr a₁)) * ExteriorAlgebra.ι A (b (Sum.inr a₂)) * pluckerForm b =
      (TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr a₂ : Fin c ⊕ Fin r))
          (insert (toLex (Sum.inr a₂)) (inlLexFinset c r)) *
        TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr a₁ : Fin c ⊕ Fin r))
          (insert (toLex (Sum.inr a₁)) (insert (toLex (Sum.inr a₂)) (inlLexFinset c r)))) •
        (lexBasis b).ExteriorAlgebra
          (insert (toLex (Sum.inr a₁)) (insert (toLex (Sum.inr a₂)) (inlLexFinset c r))) := by
  have hp₂ : toLex (Sum.inr a₂ : Fin c ⊕ Fin r) ∉ inlLexFinset c r := by
    simp [inlLexFinset, inlLexEmb]
  have hp₁ : toLex (Sum.inr a₁ : Fin c ⊕ Fin r) ∉
      insert (toLex (Sum.inr a₂)) (inlLexFinset c r) := by
    simp [inlLexFinset, inlLexEmb, ha.ne]
  have hb₁ : b (Sum.inr a₁) = lexBasis b (toLex (Sum.inr a₁)) := by simp [lexBasis]
  have hb₂ : b (Sum.inr a₂) = lexBasis b (toLex (Sum.inr a₂)) := by simp [lexBasis]
  have hm₂ : ExteriorAlgebra.ι A (lexBasis b (toLex (Sum.inr a₂))) *
      (lexBasis b).ExteriorAlgebra (inlLexFinset c r) =
      TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr a₂))
        (insert (toLex (Sum.inr a₂)) (inlLexFinset c r)) •
        (lexBasis b).ExteriorAlgebra (insert (toLex (Sum.inr a₂)) (inlLexFinset c r)) := by
    rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right hp₂]
    rfl
  have hm₁ : ExteriorAlgebra.ι A (lexBasis b (toLex (Sum.inr a₁))) *
      (lexBasis b).ExteriorAlgebra (insert (toLex (Sum.inr a₂)) (inlLexFinset c r)) =
      TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr a₁))
        (insert (toLex (Sum.inr a₁)) (insert (toLex (Sum.inr a₂)) (inlLexFinset c r))) •
        (lexBasis b).ExteriorAlgebra
          (insert (toLex (Sum.inr a₁)) (insert (toLex (Sum.inr a₂)) (inlLexFinset c r))) := by
    rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right hp₁]
    rfl
  rw [hb₁, hb₂, pluckerForm_eq_lexBasis_exteriorAlgebra, mul_assoc, hm₂, mul_smul_comm, hm₁,
    smul_smul, mul_comm]

private lemma insert_inr_pair_ne (c : ℕ) {r : ℕ}
    {q p : {p : Fin r × Fin r // p.1 < p.2}} (hqp : q ≠ p) :
    insert (toLex (Sum.inr q.1.1)) (insert (toLex (Sum.inr q.1.2)) (inlLexFinset c r)) ≠
      insert (toLex (Sum.inr p.1.1)) (insert (toLex (Sum.inr p.1.2)) (inlLexFinset c r)) := by
  intro hset
  have hmem {a b₁ b₂ : Fin r}
      (hm : toLex (Sum.inr a : Fin c ⊕ Fin r) ∈
        insert (toLex (Sum.inr b₁)) (insert (toLex (Sum.inr b₂)) (inlLexFinset c r))) :
      a = b₁ ∨ a = b₂ := by
    rcases Finset.mem_insert.mp hm with h1 | h1
    · exact Or.inl (Sum.inr_injective (toLex.injective h1))
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact Or.inr (Sum.inr_injective (toLex.injective h2))
      · exfalso
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h2
        exact Sum.inl_ne_inr (toLex.injective hj)
  have hq1 := hmem (hset ▸ Finset.mem_insert_self _ _)
  have hq2 := hmem (hset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hp1 := hmem (hset.symm ▸ Finset.mem_insert_self _ _)
  have hp2 := hmem (hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  apply hqp
  apply Subtype.ext
  have := q.2
  have := p.2
  ext <;> omega

/-- **Algebraic Frobenius–Pfaffian integrability criterion (`TFAE`)**: for a split finite `A`-basis
`b : Module.Basis (Fin c ⊕ Fin r) A Ω[A⁄k]` and the `A`-submodule `F` of `Derivation k A A`
spanned by the dual derivations `b.coord (Sum.inr a)` (`a : Fin r`), the following three conditions
are equivalent:
1. `Derivation.IsInvolutive F`;
2. `∀ ω ∈ conormalSubmodule F, extDeriv k A ω ∈ wedgeOneSubmodule (conormalSubmodule F)`;
3. `∀ i : Fin c, extDeriv k A (b (Sum.inl i)) * pluckerForm b = 0`. -/
theorem frobeniusPfaffian_tfae :
    List.TFAE
      [Derivation.IsInvolutive
          (Submodule.span A (Set.range fun a : Fin r ↦
            linearMapEquivDerivation k A (b.coord (Sum.inr a)))),
        ∀ ω ∈ conormalSubmodule
            (Submodule.span A (Set.range fun a : Fin r ↦
              linearMapEquivDerivation k A (b.coord (Sum.inr a)))),
          extDeriv k A ω ∈ wedgeOneSubmodule
            (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
              linearMapEquivDerivation k A (b.coord (Sum.inr a))))),
        ∀ i : Fin c, extDeriv k A (b (Sum.inl i)) * pluckerForm b = 0] := by
  set F := Submodule.span A (Set.range fun a : Fin r ↦
    linearMapEquivDerivation k A (b.coord (Sum.inr a)))
  tfae_have 1 → 2 := by
    intro hinv ω hω
    obtain ⟨ζ, hζ, coeff, hdecomp⟩ :=
      two_form_eq_conormal_add_inr_sum b (extDeriv_mem_exteriorPower_two ω)
    have hsum_zero : ∑ p : {p : Fin r × Fin r // p.1 < p.2},
        coeff p • (ExteriorAlgebra.ι A (b (Sum.inr p.1.1)) *
          ExteriorAlgebra.ι A (b (Sum.inr p.1.2))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      let va := linearMapEquivDerivation k A (b.coord (Sum.inr p.1.1))
      let vb := linearMapEquivDerivation k A (b.coord (Sum.inr p.1.2))
      have hva : va ∈ F := Submodule.subset_span ⟨p.1.1, rfl⟩
      have hvb : vb ∈ F := Submodule.subset_span ⟨p.1.2, rfl⟩
      have hpair_d : bivectorPair va vb (extDeriv k A ω) = 0 := by
        rw [bivectorPair_extDeriv, mem_conormalSubmodule_iff.mp hω hvb,
          mem_conormalSubmodule_iff.mp hω hva,
          mem_conormalSubmodule_iff.mp hω (Derivation.isInvolutive_iff.mp hinv hva hvb),
          map_zero, map_zero, sub_self, sub_self]
      have hpair_rhs : bivectorPair va vb (extDeriv k A ω) = coeff p := by
        rw [hdecomp, map_add, bivectorPair_eq_zero_of_mem_wedgeOneSubmodule hζ hva hvb, zero_add,
          map_sum, Finset.sum_eq_single p]
        · rw [map_smul, bivectorPair_ι_mul_ι]
          have h11 : va.liftKaehlerDifferential (b (Sum.inr p.1.1)) = 1 := by
            change ((linearMapEquivDerivation k A).symm va) (b (Sum.inr p.1.1)) = 1
            simp [va, Module.Basis.coord_apply, Module.Basis.repr_self]
          have h22 : vb.liftKaehlerDifferential (b (Sum.inr p.1.2)) = 1 := by
            change ((linearMapEquivDerivation k A).symm vb) (b (Sum.inr p.1.2)) = 1
            simp [vb, Module.Basis.coord_apply, Module.Basis.repr_self]
          have h12 : va.liftKaehlerDifferential (b (Sum.inr p.1.2)) = 0 := by
            change ((linearMapEquivDerivation k A).symm va) (b (Sum.inr p.1.2)) = 0
            simp [va, Module.Basis.coord_apply, Module.Basis.repr_self, p.2.ne.symm]
          rw [h11, h22, h12, mul_one, zero_mul, sub_zero, smul_eq_mul, mul_one]
        · intro q _ hqp
          rw [map_smul, bivectorPair_ι_mul_ι]
          have hne : q.1 ≠ p.1 := fun h ↦ hqp (Subtype.ext h)
          have hcoord (x y : Fin r) :
              (linearMapEquivDerivation k A (b.coord (Sum.inr x))).liftKaehlerDifferential
                (b (Sum.inr y)) = if x = y then 1 else 0 := by
            change ((linearMapEquivDerivation k A).symm
              (linearMapEquivDerivation k A (b.coord (Sum.inr x)))) (b (Sum.inr y)) = _
            rw [LinearEquiv.symm_apply_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_apply]
            by_cases hxy : x = y <;> simp [hxy, eq_comm]
          rw [hcoord p.1.1 q.1.1, hcoord p.1.2 q.1.2, hcoord p.1.1 q.1.2, hcoord p.1.2 q.1.1]
          have hnot1 : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h₁, h₂⟩ ↦
            hne (Prod.ext h₁.symm h₂.symm)
          have hnot2 : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
            rintro ⟨h₁, h₂⟩
            have hlt1 := q.2
            have hlt2 := p.2
            omega
          split_ifs with c1 c2 c3 c4 <;> simp_all
        · simp
      rw [← hpair_rhs, hpair_d, zero_smul]
    rw [hdecomp, hsum_zero, add_zero]
    exact hζ
  tfae_have 2 → 3 := by
    intro hdiff i
    have hi : b (Sum.inl i) ∈ conormalSubmodule F := by
      rw [conormalSubmodule_span_dual_inr]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact mul_pluckerForm_eq_zero_of_mem_wedgeOneSubmodule_conormal b (hdiff _ hi)
  tfae_have 3 → 2 := by
    intro hplucker ω hω
    have hbasis_in : ∀ i : Fin c,
        extDeriv k A (b (Sum.inl i)) ∈ wedgeOneSubmodule (conormalSubmodule F) := by
      intro i
      obtain ⟨ζ, hζ, coeff, hdecomp⟩ :=
        two_form_eq_conormal_add_inr_sum b (extDeriv_mem_exteriorPower_two (b (Sum.inl i)))
      have hmul := hplucker i
      rw [hdecomp, add_mul,
        mul_pluckerForm_eq_zero_of_mem_wedgeOneSubmodule_conormal b hζ, zero_add,
        Finset.sum_mul] at hmul
      have hcoeff : ∀ p : {p : Fin r × Fin r // p.1 < p.2}, coeff p = 0 := by
        intro p
        let s_p : Finset (Fin c ⊕ₗ Fin r) :=
          insert (toLex (Sum.inr p.1.1)) (insert (toLex (Sum.inr p.1.2)) (inlLexFinset c r))
        have hrepr := congrArg ((lexBasis b).ExteriorAlgebra.coord s_p) hmul
        rw [map_sum, map_zero, Finset.sum_eq_single p] at hrepr
        · rw [smul_mul_assoc, ι_inr_mul_ι_inr_mul_pluckerForm b p.2, map_smul, map_zsmul_unit,
            Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            Units.smul_def, smul_eq_mul] at hrepr
          rcases Int.units_eq_one_or
              (TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr p.1.2 : Fin c ⊕ Fin r))
                (insert (toLex (Sum.inr p.1.2)) (inlLexFinset c r)) *
              TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr p.1.1 : Fin c ⊕ Fin r))
                s_p) with hs | hs
          · rw [hs] at hrepr
            simpa using hrepr
          · rw [hs] at hrepr
            simpa using congrArg Neg.neg hrepr
        · intro q _ hqp
          rw [smul_mul_assoc, ι_inr_mul_ι_inr_mul_pluckerForm b q.2, map_smul, map_zsmul_unit,
            Module.Basis.coord_apply, Module.Basis.repr_self]
          have hset_ne := insert_inr_pair_ne c hqp
          rw [Finsupp.single_eq_of_ne hset_ne.symm, smul_zero, smul_zero]
        · simp
      have hsum0 : ∑ p : {p : Fin r × Fin r // p.1 < p.2},
          coeff p • (ExteriorAlgebra.ι A (b (Sum.inr p.1.1)) *
            ExteriorAlgebra.ι A (b (Sum.inr p.1.2))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by rw [hcoeff p, zero_smul]
      rwa [hdecomp, hsum0, add_zero]
    rw [conormalSubmodule_span_dual_inr] at hω
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun a x hx_con hx ↦ ?_) hω
    · obtain ⟨i, rfl⟩ := hx
      exact hbasis_in i
    · rw [extDeriv_smul]
      have hx_mem : x ∈ conormalSubmodule F := by
        rw [conormalSubmodule_span_dual_inr]
        exact hx_con
      exact add_mem (ι_mul_ι_mem_wedgeOneSubmodule_right (D k A a) hx_mem)
        (Submodule.smul_mem _ a hx)
  tfae_have 2 → 1 := by
    intro hdiff
    rw [Derivation.isInvolutive_iff]
    intro v hv w hw
    rw [mem_span_dual_inr_iff]
    intro i
    have hi : b (Sum.inl i) ∈ conormalSubmodule F := by
      rw [conormalSubmodule_span_dual_inr]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h0 := bivectorPair_eq_zero_of_mem_wedgeOneSubmodule (hdiff _ hi) hv hw
    rw [bivectorPair_extDeriv, mem_conormalSubmodule_iff.mp hi hw,
      mem_conormalSubmodule_iff.mp hi hv, map_zero, map_zero, sub_self, zero_sub,
      neg_eq_zero] at h0
    exact h0
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (ii)` of the algebraic Frobenius–Pfaffian theorem. -/
theorem isInvolutive_iff_forall_extDeriv_mem_wedgeOneSubmodule :
    Derivation.IsInvolutive
        (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))) ↔
      ∀ ω ∈ conormalSubmodule
          (Submodule.span A (Set.range fun a : Fin r ↦
            linearMapEquivDerivation k A (b.coord (Sum.inr a)))),
        extDeriv k A ω ∈ wedgeOneSubmodule
          (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
            linearMapEquivDerivation k A (b.coord (Sum.inr a))))) :=
  (frobeniusPfaffian_tfae b).out 1 2

/-- Pairwise equivalence `(ii) ↔ (iii)` of the algebraic Frobenius–Pfaffian theorem. -/
theorem forall_extDeriv_mem_wedgeOneSubmodule_iff_mul_pluckerForm_eq_zero :
    (∀ ω ∈ conormalSubmodule
        (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))),
      extDeriv k A ω ∈ wedgeOneSubmodule
        (conormalSubmodule (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))))) ↔
      ∀ i : Fin c, extDeriv k A (b (Sum.inl i)) * pluckerForm b = 0 :=
  (frobeniusPfaffian_tfae b).out 2 3

/-- Pairwise equivalence `(i) ↔ (iii)` of the algebraic Frobenius–Pfaffian theorem. -/
theorem isInvolutive_iff_forall_extDeriv_mul_pluckerForm_eq_zero :
    Derivation.IsInvolutive
        (Submodule.span A (Set.range fun a : Fin r ↦
          linearMapEquivDerivation k A (b.coord (Sum.inr a)))) ↔
      ∀ i : Fin c, extDeriv k A (b (Sum.inl i)) * pluckerForm b = 0 :=
  (frobeniusPfaffian_tfae b).out 1 3

end FrobeniusPfaffian

/-! ### Integrable `1`-form kernels, contact counterexample, and closed pencils over fields -/

section KerFormAndPencils

section CommRing

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The kernel `A`-submodule `F_ω = {v : Derivation k A A | v.liftKaehlerDifferential ω = 0}` cut
out by a Kähler `1`-form `ω : Ω[A⁄k]`. -/
noncomputable def kerForm (ω : Ω[A⁄k]) : Submodule A (Derivation k A A) :=
  LinearMap.ker ((LinearMap.applyₗ ω).comp
    (linearMapEquivDerivation k A (M := A)).symm.toLinearMap)

/-- Definitional unfolding of `KaehlerDifferential.kerForm`. -/
theorem kerForm_def (ω : Ω[A⁄k]) :
    kerForm ω =
      LinearMap.ker ((LinearMap.applyₗ ω).comp
        (linearMapEquivDerivation k A (M := A)).symm.toLinearMap) := by
  rfl

/-- Membership characterization for `KaehlerDifferential.kerForm`. -/
@[simp, grind =]
theorem mem_kerForm_iff {ω : Ω[A⁄k]} {v : Derivation k A A} :
    v ∈ kerForm ω ↔ v.liftKaehlerDifferential ω = 0 := by
  rfl

/-- Every `1`-form `ω : Ω[A⁄k]` belongs to the conormal submodule of its kernel `kerForm ω`. -/
theorem mem_conormalSubmodule_kerForm (ω : Ω[A⁄k]) :
    ω ∈ conormalSubmodule (kerForm ω) :=
  mem_conormalSubmodule_iff.mpr fun _ hv ↦ mem_kerForm_iff.mp hv

/-- If `dω = ι θ ∧ ι ω` for some `1`-form `θ : Ω[A⁄k]`, then the derivation kernel `kerForm ω` is
involutive. -/
theorem isInvolutive_kerForm_of_extDeriv_eq_ι_mul_ι {ω : Ω[A⁄k]}
    (hω : ∃ θ : Ω[A⁄k], extDeriv k A ω = ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A ω) :
    Derivation.IsInvolutive (kerForm ω) := by
  obtain ⟨θ, hθ⟩ := hω
  rw [Derivation.isInvolutive_iff]
  intro v hv w hw
  rw [mem_kerForm_iff] at hv hw ⊢
  have hpair := bivectorPair_extDeriv v w ω
  rw [hθ, bivectorPair_ι_mul_ι, hv, hw, mul_zero, zero_mul, sub_self, map_zero, map_zero,
    sub_self, zero_sub, eq_comm, neg_eq_zero] at hpair
  exact hpair

/-- Every closed `1`-form (`extDeriv k A ω = 0`) has involutive derivation kernel `kerForm ω`. -/
theorem isInvolutive_kerForm_of_extDeriv_eq_zero {ω : Ω[A⁄k]} (hω : extDeriv k A ω = 0) :
    Derivation.IsInvolutive (kerForm ω) :=
  isInvolutive_kerForm_of_extDeriv_eq_ι_mul_ι ⟨0, by rw [hω, map_zero, zero_mul]⟩

/-- Over an integral domain `A`, if `dω = ι θ ∧ ι ω` for some `θ : Ω[A⁄k]`, then `kerForm ω` is an
algebraic foliation on `A` over `k`. -/
theorem isAlgebraicFoliation_kerForm_of_extDeriv_eq_ι_mul_ι [IsDomain A] {ω : Ω[A⁄k]}
    (hω : ∃ θ : Ω[A⁄k], extDeriv k A ω = ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A ω) :
    Derivation.IsAlgebraicFoliation (kerForm ω) :=
  Derivation.isAlgebraicFoliation_iff.mpr
    ⟨LinearMap.isSaturated_ker _, isInvolutive_kerForm_of_extDeriv_eq_ι_mul_ι hω⟩

/-- Over an integral domain `A`, every closed `1`-form (`extDeriv k A ω = 0`) defines an algebraic
foliation `kerForm ω` on `A` over `k`. -/
theorem isAlgebraicFoliation_kerForm_of_extDeriv_eq_zero [IsDomain A] {ω : Ω[A⁄k]}
    (hω : extDeriv k A ω = 0) :
    Derivation.IsAlgebraicFoliation (kerForm ω) :=
  isAlgebraicFoliation_kerForm_of_extDeriv_eq_ι_mul_ι ⟨0, by rw [hω, map_zero, zero_mul]⟩

/-- Over any commutative `k`-algebra `A`, if `ω₁, ω₂ : Ω[A⁄k]` are closed
(`extDeriv k A ω₁ = 0`, `extDeriv k A ω₂ = 0`) and `ω₂ = g • ω₁`, then
`ι(D k A g) * ι ω₁ = 0`. -/
theorem ι_D_mul_ι_eq_zero_of_extDeriv_eq_zero {ω₁ ω₂ : Ω[A⁄k]} {g : A}
    (hd₁ : extDeriv k A ω₁ = 0) (hd₂ : extDeriv k A ω₂ = 0) (hg : ω₂ = g • ω₁) :
    ExteriorAlgebra.ι A (D k A g) * ExteriorAlgebra.ι A ω₁ = 0 := by
  have hd := extDeriv_smul (k := k) g ω₁
  rw [← hg, hd₂, hd₁, smul_zero, add_zero] at hd
  exact hd.symm

/-- Over any nontrivial base ring `k` and commutative `k`-algebra `A`, if `ω₁, ω₂ : Ω[A⁄k]` are
`k`-linearly independent and `ω₂ = g • ω₁`, then `g ∉ Set.range (algebraMap k A)`. -/
theorem not_mem_range_algebraMap_of_linearIndependent [Nontrivial k] {ω₁ ω₂ : Ω[A⁄k]} {g : A}
    (hli : LinearIndependent k ![ω₁, ω₂]) (hg : ω₂ = g • ω₁) :
    g ∉ Set.range (algebraMap k A) := by
  rintro ⟨c, rfl⟩
  have hrel : c • (![ω₁, ω₂] (0 : Fin 2)) + (-1 : k) • (![ω₁, ω₂] (1 : Fin 2)) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul,
      one_smul, hg, algebraMap_smul, ← sub_eq_add_neg, sub_self]
  have h01 := (LinearIndependent.pair_iff.mp hli c (-1) hrel).2
  exact neg_ne_zero.mpr one_ne_zero h01

end CommRing

/-! ### Contact `1`-form counterexample on `MvPolynomial (Fin 3) ℚ` -/

section ContactCounterexample

/-- On `A = MvPolynomial (Fin 3) ℚ`, the standard contact `1`-form
`α = D ℚ A (X 2) - X 0 • D ℚ A (X 1)` satisfies `dα ∧ ι(α) ≠ 0`. -/
theorem extDeriv_contactForm_mul_ne_zero :
    let α : Ω[MvPolynomial (Fin 3) ℚ⁄ℚ] :=
      D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 2) -
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
          D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1)
    extDeriv ℚ (MvPolynomial (Fin 3) ℚ) α * ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) α ≠ 0 := by
  let b := mvPolynomialBasis ℚ (Fin 3)
  let α : Ω[MvPolynomial (Fin 3) ℚ⁄ℚ] :=
    D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 2) -
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
        D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1)
  change extDeriv ℚ (MvPolynomial (Fin 3) ℚ) α *
    ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) α ≠ 0
  intro hzero
  have hdα : extDeriv ℚ (MvPolynomial (Fin 3) ℚ) α =
      -(ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 0) *
        ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 1)) := by
    simp only [α, b, mvPolynomialBasis_apply, map_sub, extDeriv_D, extDeriv_smul_D, zero_sub]
  have hα : ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) α =
      ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 2) -
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
          ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 1) := by
    simp only [α, b, mvPolynomialBasis_apply, map_sub, map_smul]
  have hprod : extDeriv ℚ (MvPolynomial (Fin 3) ℚ) α *
      ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) α =
      -(b.ExteriorAlgebra Finset.univ) := by
    have huniv : b.ExteriorAlgebra Finset.univ =
        ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 0) *
          ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 1) *
          ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 2) := by
      rw [b.exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ]
      simp [List.finRange_succ, mul_assoc]
    have hsq : ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 0) *
        ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 1) *
        ExteriorAlgebra.ι (MvPolynomial (Fin 3) ℚ) (b 1) = 0 := by
      rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
    rw [hdα, hα, mul_sub, neg_mul, neg_mul, mul_smul_comm, hsq, smul_zero, neg_zero, sub_zero,
      huniv]
  rw [hprod, neg_eq_zero] at hzero
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) = 0 := by
    have hrepr := congrArg (fun u ↦ b.ExteriorAlgebra.repr u Finset.univ) hzero
    simpa only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.zero_apply] using hrepr
  exact one_ne_zero h1

/-- On `A = MvPolynomial (Fin 3) ℚ`, the kernel `kerForm α` of the contact `1`-form
`α = D ℚ A (X 2) - X 0 • D ℚ A (X 1)` is not involutive. -/
theorem not_isInvolutive_kerForm_contactForm :
    ¬ Derivation.IsInvolutive
      (kerForm (D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 2) -
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
          D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1))) := by
  let α : Ω[MvPolynomial (Fin 3) ℚ⁄ℚ] :=
    D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 2) -
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
        D ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1)
  let v₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 0
  let v₁₂ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 1 +
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 2
  intro hinv
  have hx20 : (2 : Fin 3) ≠ 0 := by decide
  have hx10 : (1 : Fin 3) ≠ 0 := by decide
  have hx21 : (2 : Fin 3) ≠ 1 := by decide
  have hx12 : (1 : Fin 3) ≠ 2 := by decide
  have hv₀ : v₀ ∈ kerForm α := by
    simp only [mem_kerForm_iff, α, v₀, map_sub, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X_of_ne hx20,
      MvPolynomial.pderiv_X_of_ne hx10, smul_zero, sub_self]
  have hv₁₂ : v₁₂ ∈ kerForm α := by
    have hlin : v₁₂.liftKaehlerDifferential =
        (MvPolynomial.pderiv (R := ℚ) (1 : Fin 3)).liftKaehlerDifferential +
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
            (MvPolynomial.pderiv (R := ℚ) (2 : Fin 3)).liftKaehlerDifferential :=
      ((linearMapEquivDerivation ℚ (MvPolynomial (Fin 3) ℚ)).symm.map_add _ _).trans
        (congrArg _ ((linearMapEquivDerivation ℚ (MvPolynomial (Fin 3) ℚ)).symm.map_smul _ _))
    rw [mem_kerForm_iff, hlin]
    simp only [α, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne hx21, MvPolynomial.pderiv_X_of_ne hx12, smul_zero, add_zero,
      zero_add, sub_self]
  have hlie : ⁅v₀, v₁₂⁆ ∈ kerForm α := Derivation.isInvolutive_iff.mp hinv hv₀ hv₁₂
  rw [mem_kerForm_iff] at hlie
  simp only [α, map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.commutator_apply, v₀, v₁₂, add_apply, smul_apply, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne hx20, MvPolynomial.pderiv_X_of_ne hx10,
    MvPolynomial.pderiv_X_of_ne hx21, MvPolynomial.pderiv_X_of_ne hx12, smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add, Derivation.map_one_eq_zero, map_zero, sub_zero] at hlie
  exact one_ne_zero hlie

end ContactCounterexample

/-! ### Closed `1`-form pencils over field extensions -/

section ClosedPencil

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Over a field extension `K / k`, if `ω₁ ≠ 0` and `ι ω₁ * ι ω₂ = 0` in `ExteriorAlgebra K Ω[K⁄k]`,
then `ω₂` is a `K`-scalar multiple of `ω₁`. -/
private lemma exists_smul_eq_of_ι_mul_ι_eq_zero {ω₁ ω₂ : Ω[K⁄k]} (hω₁ : ω₁ ≠ 0)
    (hwedge : ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K ω₂ = 0) :
    ∃ g : K, ω₂ = g • ω₁ := by
  by_contra hnot
  have hmem : ω₂ ∉ Submodule.span K ({ω₁} : Set Ω[K⁄k]) := by
    intro hm
    rw [Submodule.mem_span_singleton] at hm
    obtain ⟨g, hg⟩ := hm
    exact hnot ⟨g, hg.symm⟩
  obtain ⟨φ₁, hφ₁ω₁, _⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule K Ω[K⁄k])) (v := ω₁) (by simp [hω₁])
  obtain ⟨φ₂, hφ₂ω₂, hφ₂ker⟩ := Submodule.exists_le_ker_of_notMem hmem
  have hφ₂ω₁ : φ₂ ω₁ = 0 := hφ₂ker (Submodule.subset_span rfl)
  let c : ExteriorAlgebra K Ω[K⁄k] →ₗ[K] K :=
    ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K Ω[K⁄k])) φ₂ ∘ₗ
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K Ω[K⁄k])) φ₁
  have hc0 : c (ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K ω₂) = 0 := by
    rw [hwedge, map_zero]
  have hc1 : c (ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K ω₂) = φ₁ ω₁ * φ₂ ω₂ := by
    have ha₁ : ExteriorAlgebra.algebraMapInv
        (algebraMap K (ExteriorAlgebra K Ω[K⁄k]) (φ₂ ω₂)) = φ₂ ω₂ :=
      ExteriorAlgebra.algebraMap_leftInverse Ω[K⁄k] (φ₂ ω₂)
    have ha₂ : ExteriorAlgebra.algebraMapInv
        (algebraMap K (ExteriorAlgebra K Ω[K⁄k]) (φ₁ ω₂)) = φ₁ ω₂ :=
      ExteriorAlgebra.algebraMap_leftInverse Ω[K⁄k] (φ₁ ω₂)
    simp only [c, LinearMap.comp_apply, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι, map_sub, map_smul, AlgHom.toLinearMap_apply,
      CliffordAlgebra.contractLeft_algebraMap, mul_zero, sub_zero, smul_eq_mul]
    rw [ha₁, ha₂, hφ₂ω₁, zero_mul, sub_zero]
  exact mul_ne_zero hφ₁ω₁ hφ₂ω₂ (hc1.symm.trans hc0)

/-- Over a field extension `K / k`, if `ω₁, ω₂ : Ω[K⁄k]` satisfy `ω₁ ≠ 0` and
`ι ω₁ * ι ω₂ = 0`, then there exists a unique scalar `g : K` such that `ω₂ = g • ω₁`. -/
theorem existsUnique_smul_of_ι_mul_ι_eq_zero {ω₁ ω₂ : Ω[K⁄k]} (hω₁ : ω₁ ≠ 0)
    (hwedge : ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K ω₂ = 0) :
    ∃! g : K, ω₂ = g • ω₁ := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_ι_mul_ι_eq_zero hω₁ hwedge
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact smul_left_injective K hω₁ (hg'.symm.trans hg)

/-- First-integral property of closed `1`-form pencils: over a field extension `K / k`, if
`ω₁ ≠ 0`, `extDeriv k K ω₁ = 0`, `extDeriv k K ω₂ = 0`, and `ω₂ = g • ω₁`, then every derivation
`v ∈ kerForm ω₁` annihilates `g` (`v g = 0`). -/
theorem apply_eq_zero_of_mem_kerForm_of_extDeriv_eq_zero {ω₁ ω₂ : Ω[K⁄k]} {g : K}
    (hω₁ : ω₁ ≠ 0) (hd₁ : extDeriv k K ω₁ = 0) (hd₂ : extDeriv k K ω₂ = 0) (hg : ω₂ = g • ω₁)
    {v : Derivation k K K} (hv : v ∈ kerForm ω₁) :
    v g = 0 := by
  have hdg : ExteriorAlgebra.ι K (D k K g) * ExteriorAlgebra.ι K ω₁ = 0 :=
    ι_D_mul_ι_eq_zero_of_extDeriv_eq_zero hd₁ hd₂ hg
  have hswap : ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K (D k K g) = 0 := by
    have hs : ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K (D k K g) +
        ExteriorAlgebra.ι K (D k K g) * ExteriorAlgebra.ι K ω₁ = 0 :=
      ExteriorAlgebra.ι_add_mul_swap ω₁ (D k K g)
    rwa [hdg, add_zero] at hs
  obtain ⟨h, hh⟩ := exists_smul_eq_of_ι_mul_ι_eq_zero hω₁ hswap
  calc
    v g = v.liftKaehlerDifferential (D k K g) := (v.liftKaehlerDifferential_comp_D g).symm
    _ = v.liftKaehlerDifferential (h • ω₁) := by rw [hh]
    _ = h • v.liftKaehlerDifferential ω₁ := map_smul _ h ω₁
    _ = 0 := by rw [mem_kerForm_iff.mp hv, smul_zero]

/-- Complete closed `1`-form pencil theorem over a field extension `K / k`: if `ω₁, ω₂ : Ω[K⁄k]`
satisfy `ω₁ ≠ 0`, `extDeriv k K ω₁ = 0`, `extDeriv k K ω₂ = 0`, and `ι ω₁ * ι ω₂ = 0`, then there
exists a unique `g : K` such that `ω₂ = g • ω₁`, `ι(D k K g) * ι ω₁ = 0`, and `v g = 0` for all
`v ∈ kerForm ω₁`. -/
theorem existsUnique_closed_pencil_ratio {ω₁ ω₂ : Ω[K⁄k]} (hω₁ : ω₁ ≠ 0)
    (hd₁ : extDeriv k K ω₁ = 0) (hd₂ : extDeriv k K ω₂ = 0)
    (hwedge : ExteriorAlgebra.ι K ω₁ * ExteriorAlgebra.ι K ω₂ = 0) :
    ∃! g : K, ω₂ = g • ω₁ ∧
      ExteriorAlgebra.ι K (D k K g) * ExteriorAlgebra.ι K ω₁ = 0 ∧
      ∀ v ∈ kerForm ω₁, v g = 0 := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_smul_of_ι_mul_ι_eq_zero hω₁ hwedge
  exact ⟨g, ⟨hg, ι_D_mul_ι_eq_zero_of_extDeriv_eq_zero hd₁ hd₂ hg,
    fun _ hv ↦ apply_eq_zero_of_mem_kerForm_of_extDeriv_eq_zero hω₁ hd₁ hd₂ hg hv⟩,
    fun g' hg' ↦ huniq g' hg'.1⟩

end ClosedPencil

end KerFormAndPencils

end KaehlerDifferential
