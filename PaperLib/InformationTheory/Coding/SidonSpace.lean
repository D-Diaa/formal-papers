module

public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Coset.Card

/-!
# Sidon Spaces and Orbit Cyclic Subspace Codes

This module develops Sidon spaces over field extensions and the cyclic orbit subspace codes they
generate:

1. **Sidon spaces (`SubspaceCode.IsSidonSpace`)**: over any field extension $E / F$, an
   $F$-subspace $V \le E$ is a *Sidon space* if whenever four nonzero elements $a, b, c, d \in V$
   satisfy $a b = c d$, the pairs of $1$-dimensional spans $\{F a, F b\}$ and $\{F c, F d\}$
   coincide. In finite-dimensional extensions $E / F$, `isSidonSpace_iff_forall_finrank_inf_le_one`
   characterizes Sidon spaces by $\dim_F(V \cap x V) \le 1$ for every $x \in E \setminus F$.
2. **Orbit cyclic subspace codes (`SubspaceCode.orbitSubspaceCode`)**: for an $F$-subspace
   $L \le E$, the multiplicative orbit $\{x L : x \in E^\times\}$ forms a constant-dimension
   $(\dim_F L)$ subspace code (`isConstantDimCode_orbitSubspaceCode`). When $\dim_F L = k \ge 1$ and
   $L$ is a Sidon space over finite fields $F \subseteq E$, the stabilizer of $L$ in $E^\times$ is
   $F^\times$, yielding cardinality $(|E| - 1) / (|F| - 1)$
   (`ncard_orbitSubspaceCode_of_isSidonSpace`) and minimum subspace distance at least $2(k - 1)$
   (`isMinDistCode_orbitSubspaceCode_of_isSidonSpace`).
3. **Explicit constructions and existence over finite fields**: constructions of Sidon spaces of
   dimension $1$ (`exists_isSidonSpace_one`), dimension $2$ for $[E : F] > 4$
   (`exists_isSidonSpace_two`), dimension $k$ whenever $k \mid [E : F]$ and $2k < [E : F]$
   (`exists_isSidonSpace_of_dvd`), and general dimension $k \ge 1$ whenever $4k \le [E : F]$
   (`exists_isSidonSpace`), together with concrete binary witnesses in $\mathbb{F}_{2^5}$.

## Main declarations

* `SubspaceCode.IsSidonSpace`, `SubspaceCode.isSidonSpace_def`,
  `SubspaceCode.isSidonSpace_iff`, `SubspaceCode.IsSidonSpace.mono`,
  `SubspaceCode.isSidonSpace_bot`, `SubspaceCode.isSidonSpace_span_singleton`,
  `SubspaceCode.IsSidonSpace.map_mulLeft`,
  `SubspaceCode.isSidonSpace_iff_forall_finrank_inf_le_one`: Sidon spaces and their intersection
  dimension characterization.
* `SubspaceCode.orbitSubspaceCode`, `SubspaceCode.orbitSubspaceCode_def`,
  `SubspaceCode.mem_orbitSubspaceCode_iff`, `SubspaceCode.isConstantDimCode_orbitSubspaceCode`,
  `SubspaceCode.mulLeft_map_eq_self_iff_mem_range_algebraMap`,
  `SubspaceCode.ncard_orbitSubspaceCode_of_isSidonSpace`,
  `SubspaceCode.isMinDistCode_orbitSubspaceCode_of_isSidonSpace`: orbit cyclic subspace codes,
  stabilizer characterization, cardinality, and minimum distance.
* `SubspaceCode.exists_isSidonSpace_one`, `SubspaceCode.exists_isSidonSpace_two`,
  `SubspaceCode.exists_isSidonSpace_of_dvd`, `SubspaceCode.exists_isSidonSpace`: existence of
  Sidon spaces over finite fields.
* `SubspaceCode.exists_isSidonSpace_zmod_two_galoisField_five`,
  `SubspaceCode.exists_orbitSubspaceCode_zmod_two_galoisField_five`,
  `SubspaceCode.not_isSidonSpace_top_galoisField_five`: concrete binary positive and negative
  witnesses on $\mathbb{F}_{2^5}$.
-/

@[expose] public section

namespace SubspaceCode

section SidonSpace

variable {F E : Type*}

/-- An $F$-subspace $V \le E$ of a field extension $E / F$ is a *Sidon space* if whenever four
nonzero elements $a, b, c, d \in V$ satisfy $a b = c d$, the pairs of $1$-dimensional $F$-spans
$\{F a, F b\}$ and $\{F c, F d\}$ coincide. -/
def IsSidonSpace (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
    (Submodule.span F {a} = Submodule.span F {c} ∧
        Submodule.span F {b} = Submodule.span F {d}) ∨
      (Submodule.span F {a} = Submodule.span F {d} ∧
        Submodule.span F {b} = Submodule.span F {c})

/-- Definitional expansion of `SubspaceCode.IsSidonSpace`. -/
lemma isSidonSpace_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) :
    IsSidonSpace F V ↔
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
        (Submodule.span F {a} = Submodule.span F {c} ∧
            Submodule.span F {b} = Submodule.span F {d}) ∨
          (Submodule.span F {a} = Submodule.span F {d} ∧
            Submodule.span F {b} = Submodule.span F {c}) :=
  Iff.rfl

/-- Equivalence characterization of `SubspaceCode.IsSidonSpace`. -/
@[simp, grind =] lemma isSidonSpace_iff [Field F] [Field E] [Algebra F E] {V : Submodule F E} :
    IsSidonSpace F V ↔
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
        (Submodule.span F {a} = Submodule.span F {c} ∧
            Submodule.span F {b} = Submodule.span F {d}) ∨
          (Submodule.span F {a} = Submodule.span F {d} ∧
            Submodule.span F {b} = Submodule.span F {c}) :=
  Iff.rfl

/-- Every sub-subspace of a Sidon space is a Sidon space. -/
lemma IsSidonSpace.mono [Field F] [Field E] [Algebra F E] {U V : Submodule F E}
    (hV : IsSidonSpace F V) (hUV : U ≤ V) :
    IsSidonSpace F U :=
  fun a ha b hb c hc d hd ↦ hV a (hUV ha) b (hUV hb) c (hUV hc) d (hUV hd)

/-- The trivial subspace $\bot$ is vacuously a Sidon space. -/
lemma isSidonSpace_bot [Field F] [Field E] [Algebra F E] :
    IsSidonSpace F (⊥ : Submodule F E) := by
  intro a ha _ _ _ _ _ _ ha0
  simp only [Submodule.mem_bot] at ha
  exact (ha0 ha).elim

private lemma span_singleton_eq_span_singleton_of_mem_of_ne_zero [Field F] [Field E] [Algebra F E]
    {u v : E} (hu : u ∈ Submodule.span F {v}) (hu0 : u ≠ 0) :
    Submodule.span F {u} = Submodule.span F {v} := by
  rcases Submodule.mem_span_singleton.mp hu with ⟨α, rfl⟩
  have hα : α ≠ 0 := fun h ↦ hu0 (by simp [h])
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr ⟨α, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_span_singleton.mpr ⟨α⁻¹, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Every $1$-dimensional (or $0$-dimensional) $F$-subspace spanned by a single element is a Sidon
space. -/
lemma isSidonSpace_span_singleton [Field F] [Field E] [Algebra F E] (v : E) :
    IsSidonSpace F (Submodule.span F {v}) := by
  intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 _
  left
  exact ⟨(span_singleton_eq_span_singleton_of_mem_of_ne_zero ha ha0).trans
      (span_singleton_eq_span_singleton_of_mem_of_ne_zero hc hc0).symm,
    (span_singleton_eq_span_singleton_of_mem_of_ne_zero hb hb0).trans
      (span_singleton_eq_span_singleton_of_mem_of_ne_zero hd hd0).symm⟩

private lemma span_singleton_mul_eq_iff [Field F] [Field E] [Algebra F E] {x u v : E}
    (hx : x ≠ 0) :
    Submodule.span F {x * u} = Submodule.span F {x * v} ↔
      Submodule.span F {u} = Submodule.span F {v} := by
  constructor
  · intro h
    have hmem : x * u ∈ Submodule.span F {x * v} :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hmul : x * (α • v) = x * u := by
      simpa [Algebra.smul_def, mul_left_comm] using hα
    have hu : α • v = u := mul_left_cancel₀ hx hmul
    by_cases hu0 : u = 0
    · subst hu0
      have hv0 : v = 0 := by
        by_contra hv0
        have hα0 : α = 0 := by
          have : α • v = 0 := hu
          exact (smul_eq_zero.mp this).resolve_right hv0
        subst hα0
        have hbot : Submodule.span F {x * v} = ⊥ := by
          simpa only [mul_zero, Submodule.span_zero_singleton] using h.symm
        have hxv : x * v = 0 := by
          have hmem2 : x * v ∈ (⊥ : Submodule F E) :=
            hbot ▸ Submodule.subset_span (Set.mem_singleton _)
          rw [Submodule.mem_bot] at hmem2
          exact hmem2
        exact hv0 ((mul_eq_zero.mp hxv).resolve_left hx)
      subst hv0
      rfl
    · exact span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (Submodule.mem_span_singleton.mpr ⟨α, hu⟩) hu0
  · intro h
    have hmem : u ∈ Submodule.span F {v} :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, rfl⟩
    have hmem' : v ∈ Submodule.span F {α • v} :=
      h.symm ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem' with ⟨β, hβ⟩
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_span_singleton.mpr ⟨α, ?_⟩
      simp [Algebra.smul_def, mul_left_comm]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_span_singleton.mpr ⟨β, ?_⟩
      calc
        β • (x * (α • v)) = x * (β • (α • v)) := by simp [Algebra.smul_def, mul_left_comm]
        _ = x * v := by rw [hβ]

/-- Multiplying a Sidon space on the left by any nonzero element $x \in E^\times$ yields a Sidon
space. -/
lemma IsSidonSpace.map_mulLeft [Field F] [Field E] [Algebra F E] {V : Submodule F E}
    (hV : IsSidonSpace F V) {x : E} (hx : x ≠ 0) :
    IsSidonSpace F (V.map (LinearMap.mulLeft F x)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ ha0 hb0 hc0 hd0 heq
  have ha' : a ≠ 0 := right_ne_zero_of_mul ha0
  have hb' : b ≠ 0 := right_ne_zero_of_mul hb0
  have hc' : c ≠ 0 := right_ne_zero_of_mul hc0
  have hd' : d ≠ 0 := right_ne_zero_of_mul hd0
  have habcd : a * b = c * d := by
    apply mul_left_cancel₀ (mul_ne_zero hx hx)
    calc
      x * x * (a * b) = (x * a) * (x * b) := by ring
      _ = (x * c) * (x * d) := heq
      _ = x * x * (c * d) := by ring
  rcases hV a ha b hb c hc d hd ha' hb' hc' hd' habcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨(span_singleton_mul_eq_iff hx).mpr h1, (span_singleton_mul_eq_iff hx).mpr h2⟩
  · right
    exact ⟨(span_singleton_mul_eq_iff hx).mpr h1, (span_singleton_mul_eq_iff hx).mpr h2⟩

/-- **Intersection Characterization of Sidon Spaces**: in a finite-dimensional field extension
$E / F$, an $F$-subspace $V \le E$ is a Sidon space if and only if $\dim_F(V \cap x V) \le 1$ for
every $x \in E \setminus F$. -/
theorem isSidonSpace_iff_forall_finrank_inf_le_one [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (V : Submodule F E) :
    IsSidonSpace F V ↔
      ∀ x : E, x ∉ Set.range (algebraMap F E) →
        Module.finrank F ↥(V ⊓ V.map (LinearMap.mulLeft F x)) ≤ 1 := by
  constructor
  · intro hV x hx
    have hx0 : x ≠ 0 := fun h ↦ hx ⟨0, by simp [h]⟩
    by_contra hgt
    have h2 : 2 ≤ Module.finrank F ↥(V ⊓ V.map (LinearMap.mulLeft F x)) := by omega
    obtain ⟨W, hWle, hWdim⟩ := Submodule.exists_le_and_finrank_eq
      (V ⊓ V.map (LinearMap.mulLeft F x)) h2
    have hWne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hWdim
      omega
    obtain ⟨y₁, hy₁W, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    have hy₁0' : (y₁ : E) ≠ 0 := by exact_mod_cast hy₁0
    have hy₁_span_dim : Module.finrank F (Submodule.span F {(y₁ : E)}) = 1 :=
      finrank_span_singleton hy₁0'
    have hnotle : ¬ W ≤ Submodule.span F {(y₁ : E)} := fun hle ↦ by
      have := Submodule.finrank_mono hle
      omega
    have hex2 : ∃ y₂ ∈ W, y₂ ∉ Submodule.span F {(y₁ : E)} := by
      by_contra hall
      push Not at hall
      exact hnotle fun z hz ↦ hall z hz
    obtain ⟨y₂, hy₂W, hy₂notmem⟩ := hex2
    have hy₂0 : y₂ ≠ 0 := fun h ↦ hy₂notmem (h ▸ Submodule.zero_mem _)
    have hy₁inf := hWle hy₁W
    have hy₂inf := hWle hy₂W
    rcases Submodule.mem_inf.mp hy₁inf with ⟨hy₁V, u₁, hu₁V, hxu₁⟩
    rcases Submodule.mem_inf.mp hy₂inf with ⟨hy₂V, u₂, hu₂V, hxu₂⟩
    simp only [LinearMap.mulLeft_apply] at hxu₁ hxu₂
    have hu₁0 : u₁ ≠ 0 := fun h ↦ hy₁0' (by simp [← hxu₁, h])
    have hu₂0 : u₂ ≠ 0 := fun h ↦ hy₂0 (by simp [← hxu₂, h])
    have hprod : (y₁ : E) * u₂ = y₂ * u₁ := by
      calc
        (y₁ : E) * u₂ = (x * u₁) * u₂ := by rw [← hxu₁]
        _ = (x * u₂) * u₁ := by ring
        _ = y₂ * u₁ := by rw [hxu₂]
    rcases hV (y₁ : E) hy₁V u₂ hu₂V y₂ hy₂V u₁ hu₁V hy₁0' hu₂0 hy₂0 hu₁0 hprod with
      ⟨h12, _⟩ | ⟨h1u, _⟩
    · have hmem : y₂ ∈ Submodule.span F {(y₁ : E)} :=
        h12 ▸ Submodule.subset_span (Set.mem_singleton _)
      exact hy₂notmem hmem
    · have hmem : (y₁ : E) ∈ Submodule.span F {u₁} :=
        h1u ▸ Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      have heq : x * u₁ = algebraMap F E α * u₁ := by
        simpa [Algebra.smul_def] using hxu₁.trans hα.symm
      exact hx ⟨α, (mul_right_cancel₀ hu₁0 heq).symm⟩
  · intro hT a ha b hb c hc d hd ha0 hb0 hc0 hd0 habcd
    let x : E := a * c⁻¹
    have hx0 : x ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hc0)
    have hxc : x * c = a := by simp [x, inv_mul_cancel_right₀ hc0]
    have hxb : x * b = d := by
      apply mul_left_cancel₀ hc0
      calc
        c * (x * b) = (x * c) * b := by ring
        _ = a * b := by rw [hxc]
        _ = c * d := habcd
    by_cases hxF : x ∈ Set.range (algebraMap F E)
    · rcases hxF with ⟨α, hα⟩
      left
      have hα0 : α ≠ 0 := fun h ↦ hx0 (by simp [← hα, h])
      have hac : α • c = a := by simpa [Algebra.smul_def, hα] using hxc
      have hbd : α • b = d := by simpa [Algebra.smul_def, hα] using hxb
      exact ⟨(span_singleton_eq_span_singleton_of_mem_of_ne_zero
          (Submodule.mem_span_singleton.mpr ⟨α, hac⟩) ha0),
        (span_singleton_eq_span_singleton_of_mem_of_ne_zero
          (Submodule.mem_span_singleton.mpr ⟨α, hbd⟩) hd0).symm⟩
    · right
      have hle1 : Module.finrank F ↥(V ⊓ V.map (LinearMap.mulLeft F x)) ≤ 1 := hT x hxF
      have hainf : a ∈ V ⊓ V.map (LinearMap.mulLeft F x) :=
        Submodule.mem_inf.mpr ⟨ha, c, hc, hxc⟩
      have hdinf : d ∈ V ⊓ V.map (LinearMap.mulLeft F x) :=
        Submodule.mem_inf.mpr ⟨hd, b, hb, hxb⟩
      have had : Submodule.span F {a} = Submodule.span F {d} := by
        have hspan_a : Submodule.span F {a} ≤ V ⊓ V.map (LinearMap.mulLeft F x) := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact hainf
        have hspan_d : Submodule.span F {d} ≤ V ⊓ V.map (LinearMap.mulLeft F x) := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact hdinf
        have heq_a : Submodule.span F {a} = V ⊓ V.map (LinearMap.mulLeft F x) := by
          have hle_a : 1 ≤ Module.finrank F ↥(V ⊓ V.map (LinearMap.mulLeft F x)) := by
            simpa only [finrank_span_singleton ha0] using Submodule.finrank_mono hspan_a
          exact Submodule.eq_of_le_of_finrank_eq hspan_a
            (by rw [finrank_span_singleton ha0]; exact le_antisymm hle_a hle1)
        have heq_d : Submodule.span F {d} = V ⊓ V.map (LinearMap.mulLeft F x) := by
          have hle_d : 1 ≤ Module.finrank F ↥(V ⊓ V.map (LinearMap.mulLeft F x)) := by
            simpa only [finrank_span_singleton hd0] using Submodule.finrank_mono hspan_d
          exact Submodule.eq_of_le_of_finrank_eq hspan_d
            (by rw [finrank_span_singleton hd0]; exact le_antisymm hle_d hle1)
        exact heq_a.trans heq_d.symm
      have hmem : d ∈ Submodule.span F {a} :=
        had ▸ Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨β, hβ⟩
      have hβc : β • c = b := by
        apply mul_left_cancel₀ hx0
        calc
          x * (β • c) = β • (x * c) := by simp [Algebra.smul_def, mul_left_comm]
          _ = β • a := by rw [hxc]
          _ = d := hβ
          _ = x * b := hxb.symm
      exact ⟨had, span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (Submodule.mem_span_singleton.mpr ⟨β, hβc⟩) hb0⟩

end SidonSpace

section OrbitSubspaceCode

variable {F E : Type*}

/-- The cyclic orbit subspace code $\mathcal{O}(L) = \{x L : x \in E^\times\}$ generated by an
$F$-subspace $L \le E$ under multiplication by nonzero elements of $E$. -/
def orbitSubspaceCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (L : Submodule F E) : Set (Submodule F E) :=
  Set.range fun x : Eˣ ↦ L.map (LinearMap.mulLeft F (x : E))

/-- Definitional expansion of `SubspaceCode.orbitSubspaceCode`. -/
lemma orbitSubspaceCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (L : Submodule F E) :
    orbitSubspaceCode F L =
      Set.range fun x : Eˣ ↦ L.map (LinearMap.mulLeft F (x : E)) :=
  rfl

/-- Membership characterization for `SubspaceCode.orbitSubspaceCode`. -/
@[simp, grind =] lemma mem_orbitSubspaceCode_iff [Field F] [Field E] [Algebra F E]
    {L U : Submodule F E} :
    U ∈ orbitSubspaceCode F L ↔ ∃ x : Eˣ, L.map (LinearMap.mulLeft F (x : E)) = U :=
  Iff.rfl

/-- Every orbit subspace code generated by a $k$-dimensional subspace $L \le E$ is a
constant-dimension $k$ subspace code. -/
theorem isConstantDimCode_orbitSubspaceCode [Field F] [Field E] [Algebra F E]
    {L : Submodule F E} {k : ℕ} (hdim : Module.finrank F L = k) :
    IsConstantDimCode k (orbitSubspaceCode F L) := by
  rintro _ ⟨x, rfl⟩
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft F (x : E))
    (mul_right_injective₀ x.ne_zero) L).finrank_eq.symm.trans hdim

/-- **Stabilizer Characterization for Sidon Spaces**: if $L \le E$ is a nonzero Sidon space in a
finite-dimensional field extension $E / F$, then $x L = L$ for $x \in E^\times$ if and only if
$x \in F^\times$. -/
theorem mulLeft_map_eq_self_iff_mem_range_algebraMap [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {L : Submodule F E} (hk : 1 ≤ Module.finrank F L)
    (hL : IsSidonSpace F L) (x : Eˣ) :
    L.map (LinearMap.mulLeft F (x : E)) = L ↔ (x : E) ∈ Set.range (algebraMap F E) := by
  constructor
  · intro heq
    by_contra hxF
    have hle1 : Module.finrank F ↥(L ⊓ L.map (LinearMap.mulLeft F (x : E))) ≤ 1 :=
      (isSidonSpace_iff_forall_finrank_inf_le_one L).mp hL (x : E) hxF
    rw [heq, inf_idem] at hle1
    have hdim1 : Module.finrank F L = 1 := by omega
    have hLne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hk
      omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    have hspan : Submodule.span F {v} = L := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_span_singleton hv0, hdim1])
      rw [Submodule.span_singleton_le_iff_mem]
      exact hvL
    have hxvL : (x : E) * v ∈ L := heq ▸ ⟨v, hvL, rfl⟩
    rw [← hspan] at hxvL
    rcases Submodule.mem_span_singleton.mp hxvL with ⟨α, hα⟩
    have hmul : (x : E) * v = algebraMap F E α * v := by
      simpa [Algebra.smul_def] using hα.symm
    exact hxF ⟨α, (mul_right_cancel₀ hv0 hmul).symm⟩
  · rintro ⟨α, hα⟩
    have hα0 : α ≠ 0 := fun h ↦ x.ne_zero (by simp [← hα, h])
    ext y
    simp only [Submodule.mem_map, LinearMap.mulLeft_apply, ← hα]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [Algebra.smul_def] using L.smul_mem α hu
    · intro hy
      refine ⟨α⁻¹ • y, L.smul_mem α⁻¹ hy, ?_⟩
      simp [Algebra.smul_def, hα0]

/-- **Orbit Cardinality for Sidon Spaces**: over finite fields $F \subseteq E$, every nonzero Sidon
space $L \le E$ generates an orbit cyclic subspace code of cardinality
$(|E| - 1) / (|F| - 1)$. -/
theorem ncard_orbitSubspaceCode_of_isSidonSpace [Field F] [Field E] [Algebra F E]
    [Fintype F] [Fintype E] {L : Submodule F E} (hk : 1 ≤ Module.finrank F L)
    (hL : IsSidonSpace F L) :
    (orbitSubspaceCode F L).ncard = (Fintype.card E - 1) / (Fintype.card F - 1) := by
  classical
  let H : Subgroup Eˣ :=
    { carrier := {x : Eˣ | (x : E) ∈ Set.range (algebraMap F E)}
      mul_mem' := by
        rintro x y ⟨α, hα⟩ ⟨β, hβ⟩
        exact ⟨α * β, by simp [map_mul, hα, hβ]⟩
      one_mem' := ⟨1, map_one _⟩
      inv_mem' := by
        rintro x ⟨α, hα⟩
        exact ⟨α⁻¹, by simp [map_inv₀, hα]⟩ }
  let φ : Eˣ → Submodule F E := fun x ↦ L.map (LinearMap.mulLeft F (x : E))
  have hφ_iff : ∀ x y : Eˣ, φ x = φ y ↔ x⁻¹ * y ∈ H := by
    intro x y
    have hstab_iff : φ (x⁻¹ * y) = L ↔ x⁻¹ * y ∈ H :=
      mulLeft_map_eq_self_iff_mem_range_algebraMap hk hL (x⁻¹ * y)
    rw [← hstab_iff]
    constructor
    · intro hxy
      calc
        L.map (LinearMap.mulLeft F ((x⁻¹ * y : Eˣ) : E)) =
            (L.map (LinearMap.mulLeft F (y : E))).map
              (LinearMap.mulLeft F ((x⁻¹ : Eˣ) : E)) := by
          rw [← Submodule.map_comp]
          congr 1; ext v; simp
        _ = (L.map (LinearMap.mulLeft F (x : E))).map
              (LinearMap.mulLeft F ((x⁻¹ : Eˣ) : E)) := by
          change (φ y).map _ = (φ x).map _
          rw [hxy]
        _ = L := by
          rw [← Submodule.map_comp]
          have hid : (LinearMap.mulLeft F ((x⁻¹ : Eˣ) : E)).comp
              (LinearMap.mulLeft F (x : E)) = LinearMap.id := by
            ext v; simp
          rw [hid, Submodule.map_id]
    · intro hstab
      calc
        L.map (LinearMap.mulLeft F (x : E)) =
            (L.map (LinearMap.mulLeft F ((x⁻¹ * y : Eˣ) : E))).map
              (LinearMap.mulLeft F (x : E)) := by
          change _ = (φ (x⁻¹ * y)).map _
          rw [hstab]
        _ = L.map (LinearMap.mulLeft F (y : E)) := by
          rw [← Submodule.map_comp]
          congr 1; ext v; simp
  let qfun : Eˣ ⧸ H → orbitSubspaceCode F L :=
    Quotient.lift (fun x ↦ ⟨φ x, ⟨x, rfl⟩⟩) fun x y hxy ↦
      Subtype.ext ((hφ_iff x y).mpr (QuotientGroup.leftRel_apply.mp hxy))
  have hinj : Function.Injective qfun := by
    rintro ⟨x⟩ ⟨y⟩ h
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr ((hφ_iff x y).mp (congrArg Subtype.val h))
  have hsurj : Function.Surjective qfun := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨Quotient.mk _ x, rfl⟩
  let e : (Eˣ ⧸ H) ≃ orbitSubspaceCode F L := Equiv.ofBijective qfun ⟨hinj, hsurj⟩
  have horb_card : (orbitSubspaceCode F L).ncard = Fintype.card (Eˣ ⧸ H) := by
    change Nat.card (orbitSubspaceCode F L) = Fintype.card (Eˣ ⧸ H)
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  let f : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hfinj : Function.Injective f := Units.map_injective (algebraMap F E).injective
  have hfrange : Set.range f = (H : Set Eˣ) := by
    ext x
    simp only [Set.mem_range, f]
    change (∃ u : Fˣ, Units.map (algebraMap F E).toMonoidHom u = x) ↔
      (x : E) ∈ Set.range (algebraMap F E)
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u : F), rfl⟩
    · rintro ⟨α, hα⟩
      have hα0 : α ≠ 0 := fun h ↦ x.ne_zero (by simp [← hα, h])
      refine ⟨Units.mk0 α hα0, ?_⟩
      ext
      exact hα
  have hstab_card : Fintype.card H = Fintype.card F - 1 := by
    rw [← Fintype.card_units]
    have heq : Fintype.card (Set.range f) = Fintype.card Fˣ :=
      (Fintype.card_congr (Equiv.ofInjective f hfinj)).symm
    rw [← heq]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      change x ∈ (H : Set Eˣ) ↔ x ∈ Set.range f
      rw [hfrange])
  have hos := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  simp only [Nat.card_eq_fintype_card] at hos
  rw [hstab_card, Fintype.card_units, ← horb_card] at hos
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F - 1 := by omega
  exact (Nat.div_eq_of_eq_mul_left hpos hos).symm

/-- **Minimum Distance of Sidon Orbit Codes**: if $L \le E$ is a $k$-dimensional Sidon space
($k \ge 1$) in a finite-dimensional field extension $E / F$, then its orbit subspace code has
minimum subspace distance at least $2(k - 1)$. -/
theorem isMinDistCode_orbitSubspaceCode_of_isSidonSpace [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {L : Submodule F E} {k : ℕ} (hdim : Module.finrank F L = k)
    (hk : 1 ≤ k) (hL : IsSidonSpace F L) :
    IsMinDistCode (2 * (k - 1)) (orbitSubspaceCode F L) := by
  rw [isMinDistCode_two_mul_sub_iff_finrank_inf_le (isConstantDimCode_orbitSubspaceCode hdim) hk]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
  let z : Eˣ := x⁻¹ * y
  have hz_not_F : (z : E) ∉ Set.range (algebraMap F E) := by
    intro hzF
    have hstab : L.map (LinearMap.mulLeft F (z : E)) = L :=
      (mulLeft_map_eq_self_iff_mem_range_algebraMap (hdim ▸ hk) hL z).mpr hzF
    apply hne
    calc
      L.map (LinearMap.mulLeft F (x : E)) =
          (L.map (LinearMap.mulLeft F (z : E))).map (LinearMap.mulLeft F (x : E)) := by rw [hstab]
      _ = L.map (LinearMap.mulLeft F (y : E)) := by
          rw [← Submodule.map_comp]
          congr 1
          ext v
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, z, Units.val_mul,
            Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ x.ne_zero, one_mul]
  have hinf_eq :
      L.map (LinearMap.mulLeft F (x : E)) ⊓ L.map (LinearMap.mulLeft F (y : E)) =
        (L ⊓ L.map (LinearMap.mulLeft F (z : E))).map (LinearMap.mulLeft F (x : E)) := by
    have hy : L.map (LinearMap.mulLeft F (y : E)) =
        (L.map (LinearMap.mulLeft F (z : E))).map (LinearMap.mulLeft F (x : E)) := by
      rw [← Submodule.map_comp]
      congr 1
      ext v
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, z, Units.val_mul,
        Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ x.ne_zero, one_mul]
    rw [hy, ← Submodule.map_inf (LinearMap.mulLeft F (x : E)) (mul_right_injective₀ x.ne_zero)]
  calc
    Module.finrank F
        ↥(L.map (LinearMap.mulLeft F (x : E)) ⊓ L.map (LinearMap.mulLeft F (y : E))) =
        Module.finrank F
          ↥((L ⊓ L.map (LinearMap.mulLeft F (z : E))).map (LinearMap.mulLeft F (x : E))) := by
      rw [hinf_eq]
    _ = Module.finrank F ↥(L ⊓ L.map (LinearMap.mulLeft F (z : E))) :=
      (Submodule.equivMapOfInjective (LinearMap.mulLeft F (x : E))
        (mul_right_injective₀ x.ne_zero) _).finrank_eq.symm
    _ ≤ 1 := (isSidonSpace_iff_forall_finrank_inf_le_one L).mp hL (z : E) hz_not_F

end OrbitSubspaceCode

section FiniteFieldExistence

/-- Over any field extension $E / F$, the $1$-dimensional subspace $F \cdot 1$ is a Sidon
space. -/
theorem exists_isSidonSpace_one (F E : Type*) [Field F] [Field E] [Algebra F E] :
    ∃ L : Submodule F E, Module.finrank F L = 1 ∧ IsSidonSpace F L :=
  ⟨Submodule.span F {(1 : E)}, finrank_span_singleton one_ne_zero,
    isSidonSpace_span_singleton (1 : E)⟩

private lemma linearIndependent_one_prim_primSq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {γ : E} (hdeg : 2 < (minpoly F γ).natDegree) :
    LinearIndependent F ![((1 : E)), γ, γ ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  let P : Polynomial F :=
    Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
      Polynomial.C (c 0)
  have hP0 : Polynomial.aeval γ P = 0 := by
    simp only [P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    calc
      algebraMap F E (c 2) * γ ^ 2 + algebraMap F E (c 1) * γ + algebraMap F E (c 0) =
          c 0 • (1 : E) + c 1 • γ + c 2 • γ ^ 2 := by
        simp only [Algebra.smul_def, mul_one]
        ring
      _ = 0 := hc
  have hdvd : minpoly F γ ∣ P := minpoly.dvd F γ hP0
  have hPeq : P = 0 := by
    by_contra hne
    have hle : (minpoly F γ).natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hPdeg : P.natDegree ≤ 2 := by
      dsimp only [P]
      compute_degree!
    omega
  intro i
  fin_cases i
  · have h0 := congrArg (fun Q : Polynomial F ↦ Q.coeff 0) hPeq
    simpa [P] using h0
  · have h1 := congrArg (fun Q : Polynomial F ↦ Q.coeff 1) hPeq
    simpa [P] using h1
  · have h2 := congrArg (fun Q : Polynomial F ↦ Q.coeff 2) hPeq
    simpa [P] using h2

/-- **Explicit $2$-Dimensional Sidon Spaces**: for any finite field extension $E / F$ of degree
$[E : F] > 4$, spanning $1$ and a primitive element $\gamma$ of $E / F$ produces a $2$-dimensional
Sidon space $F \oplus F \gamma \le E$. -/
theorem exists_isSidonSpace_two (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] (hn : 4 < Module.finrank F E) :
    ∃ L : Submodule F E, Module.finrank F L = 2 ∧ IsSidonSpace F L := by
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element_of_finite_top (F := F) (E := E)
  have hint : IsIntegral F γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_eq : (minpoly F γ).natDegree = Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank hint, hγ]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  have hli3 : LinearIndependent F ![(1 : E), γ, γ ^ 2] :=
    linearIndependent_one_prim_primSq (by omega)
  have hli2 : LinearIndependent F ![(1 : E), γ] := by
    have hcomp := hli3.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
    convert hcomp using 1
    ext i
    fin_cases i <;> rfl
  let L : Submodule F E := Submodule.span F (Set.range ![(1 : E), γ])
  have hL_eq : L = Submodule.span F ({(1 : E), γ} : Set E) := by
    simp [L, Matrix.range_cons, Set.pair_comm]
  have hL_dim : Module.finrank F L = 2 := by
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  refine ⟨L, hL_dim, ?_⟩
  rw [isSidonSpace_iff_forall_finrank_inf_le_one]
  intro x hxF
  by_contra hgt
  have hge2 : 2 ≤ Module.finrank F ↥(L ⊓ L.map (LinearMap.mulLeft F x)) := by omega
  have heq : L ⊓ L.map (LinearMap.mulLeft F x) = L :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left
      (le_antisymm (Submodule.finrank_mono inf_le_left) (hL_dim ▸ hge2))
  have hle_map : L ≤ L.map (LinearMap.mulLeft F x) := heq.symm.le.trans inf_le_right
  have h1_mem : (1 : E) ∈ L.map (LinearMap.mulLeft F x) :=
    hle_map (hL_eq ▸ Submodule.subset_span (by simp))
  have hγ_mem : γ ∈ L.map (LinearMap.mulLeft F x) :=
    hle_map (hL_eq ▸ Submodule.subset_span (by simp))
  rcases h1_mem with ⟨u, huL, hxu⟩
  rcases hγ_mem with ⟨v, hvL, hxv⟩
  simp only [LinearMap.mulLeft_apply] at hxu hxv
  change u ∈ L at huL
  change v ∈ L at hvL
  rw [hL_eq, Submodule.mem_span_pair] at huL hvL
  rcases huL with ⟨u₀, u₁, rfl⟩
  rcases hvL with ⟨v₀, v₁, rfl⟩
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxu
  have hcomb : u₁ • γ ^ 2 + (u₀ - v₁) • γ + (-v₀) • (1 : E) = 0 := by
    apply mul_left_cancel₀ hx0
    calc
      x * (u₁ • γ ^ 2 + (u₀ - v₁) • γ + (-v₀) • (1 : E)) =
          (x * (u₀ • (1 : E) + u₁ • γ)) * γ - x * (v₀ • (1 : E) + v₁ • γ) := by
        simp only [Algebra.smul_def, map_sub, map_neg, mul_one]
        ring
      _ = 1 * γ - γ := by rw [hxu, hxv]
      _ = x * 0 := by ring
  have hcoeff := Fintype.linearIndependent_iff.mp hli3 ![-v₀, u₀ - v₁, u₁] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    calc
      (-v₀) • (1 : E) + (u₀ - v₁) • γ + u₁ • γ ^ 2 =
          u₁ • γ ^ 2 + (u₀ - v₁) • γ + (-v₀) • (1 : E) := by abel
      _ = 0 := hcomb)
  have hu₁0 : u₁ = 0 := hcoeff 2
  rw [hu₁0, zero_smul, add_zero, Algebra.smul_def, mul_one] at hxu
  have hu₀0 : algebraMap F E u₀ ≠ 0 := fun h ↦ by simp [h] at hxu
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu₀0 (by simp [h])
  refine hxF ⟨u₀⁻¹, ?_⟩
  apply mul_right_cancel₀ hu₀0
  calc
    algebraMap F E u₀⁻¹ * algebraMap F E u₀ = algebraMap F E (u₀⁻¹ * u₀) :=
      (map_mul _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hu₀_ne, map_one]
    _ = x * algebraMap F E u₀ := hxu.symm

@[instance_reducible]
private noncomputable def sidonExtAlgebra (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (r : ℕ) (hr : Module.finrank (ZMod p) F = r)
    {k : ℕ} (hk : 1 ≤ k) : Algebra F (GaloisField p (r * k)) := by
  have hpos : 0 < r := hr ▸ Module.finrank_pos
  have hne : r * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos hk)
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) (GaloisField p (r * k)) := by
    rw [GaloisField.finrank p hne, hr]
    exact dvd_mul_right r k
  exact RingHom.toAlgebra (FiniteField.nonempty_algHom_of_finrank_dvd hdvd).some.toRingHom

private lemma finrank_sidonExt (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (r : ℕ) (hr : Module.finrank (ZMod p) F = r)
    {k : ℕ} (hk : 1 ≤ k) [Algebra F (GaloisField p (r * k))] :
    Module.finrank F (GaloisField p (r * k)) = k := by
  have hpos : 0 < r := hr ▸ Module.finrank_pos
  have hne : r * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos hk)
  have hmul := Module.finrank_mul_finrank (ZMod p) F (GaloisField p (r * k))
  rw [GaloisField.finrank p hne, hr] at hmul
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private lemma mem_range_algebraMap_of_pow_card_eq {F K : Type*} [Field F] [Finite F]
    [Field K] [Finite K] [Algebra F K] {z : K} (hz : z ^ Nat.card F = z) :
    z ∈ Set.range (algebraMap F K) := by
  cases nonempty_fintype F
  cases nonempty_fintype K
  classical
  let q : ℕ := Fintype.card F
  have hzq : z ^ q = z := by simpa [q, Nat.card_eq_fintype_card] using hz
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hP0 : P ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun Q : Polynomial K ↦ Q.coeff q) h
    have hq1 : q ≠ 1 := by omega
    have hX : (Polynomial.X : Polynomial K).coeff q = 0 := Polynomial.coeff_X_of_ne_one hq1
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, hX, sub_zero,
      Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hPdeg : P.natDegree = q := by
    have hlt :
        (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
      simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let S : Finset K := Finset.univ.image (algebraMap F K)
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    dsimp only [P]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, ← map_pow]
    change algebraMap F K (c ^ Fintype.card F) - algebraMap F K c = 0
    rw [FiniteField.pow_card, sub_self]
  have hroot_le : P.roots.toFinset.card ≤ q := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hPdeg
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hz_mem : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    dsimp only [P]
    simp [hzq]
  rw [← hSeq] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private lemma exists_isSidonSpace_of_subfield_of_three_mul_le {F K E : Type*}
    [Field F] [Finite F] [Field K] [Finite K] [Field E] [Finite E]
    [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    (hE : 3 ≤ Module.finrank K E) :
    ∃ L : Submodule F E, Module.finrank F L = Module.finrank F K ∧ IsSidonSpace F L := by
  cases nonempty_fintype F
  cases nonempty_fintype K
  cases nonempty_fintype E
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element_of_finite_top (F := K) (E := E)
  have hint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_eq : (minpoly K γ).natDegree = Module.finrank K E := by
    rw [← IntermediateField.adjoin.finrank hint, hγ]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  have hli3 : LinearIndependent K ![(1 : E), γ, γ ^ 2] :=
    linearIndependent_one_prim_primSq (by omega)
  let q : ℕ := Fintype.card F
  have hq0 : q ≠ 0 := Fintype.card_ne_zero
  have hpF : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hcharK : CharP K (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F K).injective (ringChar F)
  let Φ : K →ₗ[F] E :=
    { toFun := fun u ↦ algebraMap K E u + algebraMap K E (u ^ q) * γ
      map_add' := fun u v ↦ by
        obtain ⟨m, _, hm⟩ := FiniteField.card F (ringChar F)
        have hadd : (u + v) ^ q = u ^ q + v ^ q := by
          change (u + v) ^ Fintype.card F = u ^ Fintype.card F + v ^ Fintype.card F
          rw [hm]
          exact add_pow_char_pow (R := K) (p := ringChar F) u v m
        simp [hadd, add_mul, add_add_add_comm]
      map_smul' := fun c u ↦ by
        have hcq : (algebraMap F K c) ^ q = algebraMap F K c := by
          rw [← map_pow, FiniteField.pow_card]
        simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, hcq,
          IsScalarTower.algebraMap_apply F K E, map_mul]
        ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hu
    have hcoeff := Fintype.linearIndependent_iff.mp hli3 ![u, u ^ q, 0] (by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_smul, add_zero,
        Algebra.smul_def, mul_one, map_zero, zero_mul] using hu)
    exact hcoeff 0
  refine ⟨LinearMap.range Φ, LinearMap.finrank_range_of_inj hΦ_inj, ?_⟩
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ ha0 hb0 hc0 hd0 habcd
  have hu₁0 : u₁ ≠ 0 := fun h ↦ ha0 (by simp [Φ, h, zero_pow hq0])
  have hu₂0 : u₂ ≠ 0 := fun h ↦ hb0 (by simp [Φ, h, zero_pow hq0])
  have hv₁0 : v₁ ≠ 0 := fun h ↦ hc0 (by simp [Φ, h, zero_pow hq0])
  have hv₂0 : v₂ ≠ 0 := fun h ↦ hd0 (by simp [Φ, h, zero_pow hq0])
  have hpoly :
      (u₁ * u₂ - v₁ * v₂) • (1 : E) +
        (u₁ * u₂ ^ q + u₁ ^ q * u₂ - v₁ * v₂ ^ q - v₁ ^ q * v₂) • γ +
        (u₁ ^ q * u₂ ^ q - v₁ ^ q * v₂ ^ q) • γ ^ 2 = 0 := by
    simp only [Algebra.smul_def, map_sub, map_add, map_mul, mul_one]
    have h1 : Φ u₁ * Φ u₂ = Φ v₁ * Φ v₂ := habcd
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h1
    linear_combination h1
  have hcoeff := Fintype.linearIndependent_iff.mp hli3
    ![u₁ * u₂ - v₁ * v₂, u₁ * u₂ ^ q + u₁ ^ q * u₂ - v₁ * v₂ ^ q - v₁ ^ q * v₂,
      u₁ ^ q * u₂ ^ q - v₁ ^ q * v₂ ^ q]
    (by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hpoly)
  have heq0 : u₁ * u₂ = v₁ * v₂ := sub_eq_zero.mp (hcoeff 0)
  have heq1 : u₁ * u₂ ^ q + u₁ ^ q * u₂ = v₁ * v₂ ^ q + v₁ ^ q * v₂ := by
    have h := hcoeff 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linear_combination h
  have hquad : (u₁ * u₂ ^ q - v₁ * v₂ ^ q) * (u₁ * u₂ ^ q - v₁ ^ q * v₂) = 0 := by
    have hp : (u₁ * u₂) ^ q = (v₁ * v₂) ^ q := congrArg (· ^ q) heq0
    simp only [mul_pow] at hp
    calc
      (u₁ * u₂ ^ q - v₁ * v₂ ^ q) * (u₁ * u₂ ^ q - v₁ ^ q * v₂) =
          (u₁ * u₂ ^ q) * (u₁ * u₂ ^ q + u₁ ^ q * u₂ - v₁ * v₂ ^ q - v₁ ^ q * v₂) -
            (u₁ * u₂ - v₁ * v₂) * (u₁ ^ q * u₂ ^ q) -
            v₁ * v₂ * (u₁ ^ q * u₂ ^ q - v₁ ^ q * v₂ ^ q) := by ring
      _ = 0 := by rw [heq1, heq0, hp]; ring
  rcases mul_eq_zero.mp hquad with hcase1 | hcase2
  · left
    have h1 : u₁ * u₂ ^ q = v₁ * v₂ ^ q := sub_eq_zero.mp hcase1
    let z : K := u₂ * v₂⁻¹
    have hz_pow : z ^ Nat.card F = z := by
      rw [Nat.card_eq_fintype_card]
      have hz0 : v₂ * v₂ ^ q ≠ 0 := mul_ne_zero hv₂0 (pow_ne_zero q hv₂0)
      apply mul_left_cancel₀ (mul_ne_zero hu₁0 hz0)
      calc
        u₁ * (v₂ * v₂ ^ q) * z ^ q = (u₁ * u₂ ^ q) * v₂ := by
          simp only [z, mul_pow, inv_pow]
          field_simp
        _ = (v₁ * v₂ ^ q) * v₂ := by rw [h1]
        _ = (v₁ * v₂) * v₂ ^ q := by ring
        _ = (u₁ * u₂) * v₂ ^ q := by rw [heq0]
        _ = u₁ * (v₂ * v₂ ^ q) * z := by
          simp only [z]
          field_simp
    rcases mem_range_algebraMap_of_pow_card_eq hz_pow with ⟨α, hα⟩
    have hu₂_eq : α • v₂ = u₂ := by
      simp only [Algebra.smul_def, hα, z]
      field_simp
    have hu₁_eq : α⁻¹ • v₁ = u₁ := by
      have hαK : algebraMap F K α⁻¹ = z⁻¹ := by
        rw [map_inv₀, hα]
      simp only [Algebra.smul_def, hαK, z, mul_inv, inv_inv]
      apply mul_right_cancel₀ hu₂0
      calc
        u₂⁻¹ * v₂ * v₁ * u₂ = v₁ * v₂ := by field_simp
        _ = u₁ * u₂ := heq0.symm
    have hΦ_u₁ : Φ u₁ = α⁻¹ • Φ v₁ := by rw [← map_smul, hu₁_eq]
    have hΦ_u₂ : Φ u₂ = α • Φ v₂ := by rw [← map_smul, hu₂_eq]
    exact ⟨span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (hΦ_u₁ ▸ Submodule.mem_span_singleton.mpr ⟨α⁻¹, rfl⟩) ha0,
      span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (hΦ_u₂ ▸ Submodule.mem_span_singleton.mpr ⟨α, rfl⟩) hb0⟩
  · right
    have h2 : u₁ * u₂ ^ q = v₁ ^ q * v₂ := sub_eq_zero.mp hcase2
    let z : K := u₁ * v₂⁻¹
    have hz_pow : z ^ Nat.card F = z := by
      rw [Nat.card_eq_fintype_card]
      have hz0 : v₂ * v₂ ^ q ≠ 0 := mul_ne_zero hv₂0 (pow_ne_zero q hv₂0)
      apply mul_left_cancel₀ (mul_ne_zero hu₂0 hz0)
      calc
        u₂ * (v₂ * v₂ ^ q) * z ^ q = (u₁ ^ q * u₂) * v₂ := by
          simp only [z, mul_pow, inv_pow]
          field_simp
        _ = (u₁ * u₂ ^ q + u₁ ^ q * u₂ - u₁ * u₂ ^ q) * v₂ := by ring
        _ = (v₁ * v₂ ^ q + v₁ ^ q * v₂ - v₁ ^ q * v₂) * v₂ := by rw [heq1, h2]
        _ = (v₁ * v₂) * v₂ ^ q := by ring
        _ = (u₁ * u₂) * v₂ ^ q := by rw [heq0]
        _ = u₂ * (v₂ * v₂ ^ q) * z := by
          simp only [z]
          field_simp
    rcases mem_range_algebraMap_of_pow_card_eq hz_pow with ⟨α, hα⟩
    have hu₁_eq : α • v₂ = u₁ := by
      simp only [Algebra.smul_def, hα, z]
      field_simp
    have hu₂_eq : α⁻¹ • v₁ = u₂ := by
      have hαK : algebraMap F K α⁻¹ = z⁻¹ := by
        rw [map_inv₀, hα]
      simp only [Algebra.smul_def, hαK, z, mul_inv, inv_inv]
      apply mul_right_cancel₀ hu₁0
      calc
        u₁⁻¹ * v₂ * v₁ * u₁ = v₁ * v₂ := by field_simp
        _ = u₁ * u₂ := heq0.symm
        _ = u₂ * u₁ := mul_comm u₁ u₂
    have hΦ_u₁ : Φ u₁ = α • Φ v₂ := by rw [← map_smul, hu₁_eq]
    have hΦ_u₂ : Φ u₂ = α⁻¹ • Φ v₁ := by rw [← map_smul, hu₂_eq]
    exact ⟨span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (hΦ_u₁ ▸ Submodule.mem_span_singleton.mpr ⟨α, rfl⟩) ha0,
      span_singleton_eq_span_singleton_of_mem_of_ne_zero
        (hΦ_u₂ ▸ Submodule.mem_span_singleton.mpr ⟨α⁻¹, rfl⟩) hb0⟩

/-- **Roth–Raviv–Tamo Construction 1**: over finite fields $F \subseteq E$, if $k \ge 1$,
$k \mid [E : F]$, and $2k < [E : F]$ (so $[E : F] \ge 3k$), then $E$ contains a $k$-dimensional
Sidon space over $F$. -/
theorem exists_isSidonSpace_of_dvd (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < Module.finrank F E)
    (hdvd : k ∣ Module.finrank F E) :
    ∃ L : Submodule F E, Module.finrank F L = k ∧ IsSidonSpace F L := by
  cases nonempty_fintype F
  cases nonempty_fintype E
  let p : ℕ := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let r : ℕ := Module.finrank (ZMod p) F
  let _ : Algebra F (GaloisField p (r * k)) := sidonExtAlgebra F p r rfl hk1
  have hKdim : Module.finrank F (GaloisField p (r * k)) = k :=
    finrank_sidonExt F p r rfl hk1
  have hdvdK : Module.finrank F (GaloisField p (r * k)) ∣ Module.finrank F E := by
    rw [hKdim]
    exact hdvd
  let ι : GaloisField p (r * k) →ₐ[F] E :=
    (FiniteField.nonempty_algHom_of_finrank_dvd hdvdK).some
  let _ : Algebra (GaloisField p (r * k)) E := RingHom.toAlgebra ι.toRingHom
  have hst : IsScalarTower F (GaloisField p (r * k)) E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (AlgHom.commutes ι c).symm
  have hmul := Module.finrank_mul_finrank F (GaloisField p (r * k)) E
  rw [hKdim] at hmul
  have hKE3 : 3 ≤ Module.finrank (GaloisField p (r * k)) E := by
    rcases hdvd with ⟨m, hm⟩
    have hm3 : 3 ≤ m := by nlinarith
    have hkm : k * Module.finrank (GaloisField p (r * k)) E = k * m := hmul.trans hm
    exact hm3.trans (Nat.mul_left_cancel (by omega : 0 < k) hkm).ge
  obtain ⟨L, hLdim, hLsidon⟩ := exists_isSidonSpace_of_subfield_of_three_mul_le (F := F) hKE3
  exact ⟨L, hLdim.trans hKdim, hLsidon⟩

private noncomputable def sidonExtensionPoly {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) (t : V × V × V × V × F × F × F) : Polynomial E :=
  let ⟨w₁, u₁₀, w₂₀, u₂₀, α₁, α₂, α₃⟩ := t
  Polynomial.C (algebraMap F E (α₁ * α₂)) * Polynomial.X ^ 2 +
    Polynomial.C (α₁ • (w₂₀ : E) + α₂ • (u₁₀ : E) - α₃ • (w₁ : E)) * Polynomial.X +
    Polynomial.C ((u₁₀ : E) * (w₂₀ : E) - (w₁ : E) * (u₂₀ : E))

private lemma sidonExtensionPoly_natDegree_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) (t : V × V × V × V × F × F × F) :
    (sidonExtensionPoly V t).natDegree ≤ 2 := by
  dsimp only [sidonExtensionPoly]
  compute_degree!

private lemma exists_sidon_step {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {V : Submodule F E} (hV : IsSidonSpace F V)
    {k : ℕ} (hk1 : 1 ≤ k) (hVdim : Module.finrank F V = k)
    (hn : 4 * (k + 1) ≤ Module.finrank F E) :
    ∃ v : E, v ∉ V ∧ IsSidonSpace F (V ⊔ Submodule.span F {v}) := by
  cases nonempty_fintype F
  cases nonempty_fintype E
  classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let T := V × V × V × V × F × F × F
  let badTuples : Finset T := Finset.univ.filter fun t ↦ t.1 ≠ 0
  let bad : Finset E :=
    (Finset.univ.filter (· ∈ V)) ∪ badTuples.biUnion fun t ↦ (sidonExtensionPoly V t).roots.toFinset
  have hVcard : (Finset.univ.filter (· ∈ V)).card = q ^ k := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := V), hVdim]
  have hTcard : badTuples.card = (q ^ k - 1) * q ^ (3 * k + 3) := by
    have hV_card : Fintype.card V = q ^ k := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V), hVdim]
    have h_ne : (Finset.univ.filter fun w : V ↦ w ≠ 0).card = q ^ k - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hV_card]
    have hbij : badTuples.card =
        (Finset.univ.filter fun w : V ↦ w ≠ 0).card *
          Fintype.card (V × V × V × F × F × F) := by
      have heq : badTuples =
          (Finset.univ.filter fun w : V ↦ w ≠ 0) ×ˢ
            (Finset.univ : Finset (V × V × V × F × F × F)) := by
        ext ⟨w₁, rest⟩
        simp only [badTuples, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ Finset.mem_mk.mpr (Multiset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩),
          fun h ↦ (Finset.mem_filter.mp (Multiset.mem_product.mp (Finset.mem_mk.mp h)).1).2⟩
      rw [heq, Finset.card_product, Finset.card_univ]
    rw [hbij, h_ne, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, hV_card]
    ring
  have hbi_le : (badTuples.biUnion fun t ↦ (sidonExtensionPoly V t).roots.toFinset).card ≤
      badTuples.card * 2 := by
    calc
      (badTuples.biUnion fun t ↦ (sidonExtensionPoly V t).roots.toFinset).card ≤
          ∑ t ∈ badTuples, (sidonExtensionPoly V t).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ badTuples, 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          exact (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (sidonExtensionPoly_natDegree_le V t))
      _ = badTuples.card * 2 := by simp
  have hbad_lt : bad.card < Fintype.card E := by
    have hE_card : Fintype.card E = q ^ Module.finrank F E :=
      Module.card_eq_pow_finrank (K := F) (V := E)
    have hpow_le : q ^ (4 * (k + 1)) ≤ q ^ Module.finrank F E :=
      Nat.pow_le_pow_right (by omega) hn
    have hstrict : q ^ k + (q ^ k - 1) * q ^ (3 * k + 3) * 2 < q ^ (4 * (k + 1)) := by
      have h1_le : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
      have hA_eq : q ^ k * q ^ (3 * k + 3) = q ^ (4 * k + 3) := by
        rw [← pow_add]; ring_nf
      have hsub_add : (q ^ k - 1) * q ^ (3 * k + 3) + q ^ (3 * k + 3) = q ^ (4 * k + 3) := by
        calc
          (q ^ k - 1) * q ^ (3 * k + 3) + q ^ (3 * k + 3) =
              ((q ^ k - 1) + 1) * q ^ (3 * k + 3) := by ring
          _ = q ^ k * q ^ (3 * k + 3) := by rw [Nat.sub_add_cancel h1_le]
          _ = q ^ (4 * k + 3) := hA_eq
      have htwice : (q ^ k - 1) * q ^ (3 * k + 3) * 2 + 2 * q ^ (3 * k + 3) =
          2 * q ^ (4 * k + 3) := by
        calc
          (q ^ k - 1) * q ^ (3 * k + 3) * 2 + 2 * q ^ (3 * k + 3) =
              2 * ((q ^ k - 1) * q ^ (3 * k + 3) + q ^ (3 * k + 3)) := by ring
          _ = 2 * q ^ (4 * k + 3) := by rw [hsub_add]
      have hqk_le : q ^ k ≤ q ^ (3 * k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hposA : 1 ≤ q ^ (3 * k + 3) := Nat.one_le_pow _ q (by omega)
      have hqk_lt : q ^ k < 2 * q ^ (3 * k + 3) := by omega
      have hlt_two : q ^ k + (q ^ k - 1) * q ^ (3 * k + 3) * 2 < 2 * q ^ (4 * k + 3) := by omega
      have htwo_le : 2 * q ^ (4 * k + 3) ≤ q ^ (4 * (k + 1)) := by
        have hp : q ^ (4 * (k + 1)) = q * q ^ (4 * k + 3) := by
          have hpow : 4 * (k + 1) = 1 + (4 * k + 3) := by ring
          rw [hpow, pow_add, pow_one]
        rw [hp]
        exact Nat.mul_le_mul_right _ hq
      exact lt_of_lt_of_le hlt_two htwo_le
    calc
      bad.card ≤ (Finset.univ.filter (· ∈ V)).card +
          (badTuples.biUnion fun t ↦ (sidonExtensionPoly V t).roots.toFinset).card :=
        Finset.card_union_le _ _
      _ ≤ q ^ k + (q ^ k - 1) * q ^ (3 * k + 3) * 2 := by
        rw [hTcard] at hbi_le
        rw [hVcard]
        exact Nat.add_le_add_left hbi_le _
      _ < q ^ (4 * (k + 1)) := hstrict
      _ ≤ Fintype.card E := hE_card ▸ hpow_le
  have hnonempty : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset E) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card E ≤ bad.card := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨v, hv_sdiff⟩ := hnonempty
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv_sdiff
  rcases hv_sdiff with ⟨_, hv_not_V_mem, hv_not_roots⟩
  have hvV : v ∉ V := by simpa using hv_not_V_mem
  refine ⟨v, hvV, ?_⟩
  let V' : Submodule F E := V ⊔ Submodule.span F {v}
  rw [isSidonSpace_iff_forall_finrank_inf_le_one]
  intro x hxF
  have hx0 : x ≠ 0 := fun h ↦ hxF ⟨0, by simp [h]⟩
  by_contra hgt
  change ¬ Module.finrank F ↥(V' ⊓ V'.map (LinearMap.mulLeft F x)) ≤ 1 at hgt
  have hge2 : 2 ≤ Module.finrank F ↥(V' ⊓ V'.map (LinearMap.mulLeft F x)) := by omega
  obtain ⟨W, hWle, hWdim⟩ := Submodule.exists_le_and_finrank_eq
    (V' ⊓ V'.map (LinearMap.mulLeft F x)) hge2
  have hV'dim : Module.finrank F V' = k + 1 := by
    rw [Submodule.finrank_sup_span_singleton hvV, hVdim]
  have hWV_pos : 1 ≤ Module.finrank F ↥(W ⊓ V) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W V
    have hsup_le : Module.finrank F ↥(W ⊔ V) ≤ Module.finrank F V' :=
      Submodule.finrank_mono (sup_le (hWle.trans inf_le_left) le_sup_left)
    omega
  have hWVne : W ⊓ V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hWV_pos
    omega
  obtain ⟨w₁_raw, hw₁_mem, hw₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWVne
  have hw₁0' : (w₁_raw : E) ≠ 0 := by exact_mod_cast hw₁0
  rcases Submodule.mem_inf.mp hw₁_mem with ⟨hw₁W, hw₁V⟩
  have hnotle : ¬ W ≤ Submodule.span F {(w₁_raw : E)} := fun hle ↦ by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hw₁0'] at this
    omega
  have hex2 : ∃ w₂_raw ∈ W, w₂_raw ∉ Submodule.span F {(w₁_raw : E)} := by
    by_contra hall
    push Not at hall
    exact hnotle fun z hz ↦ hall z hz
  obtain ⟨w₂_raw, hw₂W, hw₂_not_span⟩ := hex2
  rcases Submodule.mem_inf.mp (hWle hw₁W) with ⟨_, u₁, hu₁V', hxu₁⟩
  rcases Submodule.mem_inf.mp (hWle hw₂W) with ⟨hw₂V', u₂, hu₂V', hxu₂⟩
  simp only [LinearMap.mulLeft_apply] at hxu₁ hxu₂
  have hmem_V' : ∀ z ∈ V', ∃ (z₀ : V) (α : F), z = (z₀ : E) + α • v := by
    intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨z₀, hz₀V, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
    exact ⟨⟨z₀, hz₀V⟩, α, rfl⟩
  rcases hmem_V' u₁ hu₁V' with ⟨u₁₀, α₁, hu₁_eq⟩
  rcases hmem_V' w₂_raw hw₂V' with ⟨w₂₀, α₂, hw₂_eq⟩
  rcases hmem_V' u₂ hu₂V' with ⟨u₂₀, α₃, hu₂_eq⟩
  let w₁ : V := ⟨(w₁_raw : E), hw₁V⟩
  let t : T := (w₁, u₁₀, w₂₀, u₂₀, α₁, α₂, α₃)
  have ht_mem : t ∈ badTuples :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hw₁0' (congrArg Subtype.val h)⟩
  have heval0 : Polynomial.eval v (sidonExtensionPoly V t) = 0 := by
    simp only [sidonExtensionPoly, t, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Algebra.smul_def, map_mul]
    have hprod : (w₁ : E) * ((u₂₀ : E) + algebraMap F E α₃ * v) =
        ((u₁₀ : E) + algebraMap F E α₁ * v) * ((w₂₀ : E) + algebraMap F E α₂ * v) := by
      calc
        (w₁ : E) * ((u₂₀ : E) + algebraMap F E α₃ * v) = (w₁_raw : E) * u₂ := by
          simp [w₁, hu₂_eq, Algebra.smul_def]
        _ = (x * u₁) * u₂ := by rw [← hxu₁]
        _ = u₁ * (x * u₂) := by ring
        _ = u₁ * w₂_raw := by rw [hxu₂]
        _ = ((u₁₀ : E) + algebraMap F E α₁ * v) * ((w₂₀ : E) + algebraMap F E α₂ * v) := by
          simp [hu₁_eq, hw₂_eq, Algebra.smul_def]
    linear_combination -hprod
  have hP_ne0 : sidonExtensionPoly V t ≠ 0 := by
    intro hP0
    have hα12 : α₁ = 0 ∨ α₂ = 0 := by
      simpa [sidonExtensionPoly, t, -map_mul] using
        congrArg (fun Q : Polynomial E ↦ Q.coeff 2) hP0
    have hc1 : α₁ • (w₂₀ : E) + α₂ • (u₁₀ : E) - α₃ • (w₁ : E) = 0 := by
      simpa [sidonExtensionPoly, t, -map_mul] using
        congrArg (fun Q : Polynomial E ↦ Q.coeff 1) hP0
    have hc0 : (u₁₀ : E) * (w₂₀ : E) - (w₁ : E) * (u₂₀ : E) = 0 := by
      simpa [sidonExtensionPoly, t, -map_mul] using
        congrArg (fun Q : Polynomial E ↦ Q.coeff 0) hP0
    rcases hα12 with rfl | rfl
    · simp only [zero_smul, zero_add] at hc1 hu₁_eq
      by_cases hα₂0 : α₂ = 0
      · subst hα₂0
        simp only [zero_smul, zero_sub, neg_eq_zero, add_zero] at hc1 hw₂_eq
        have hα₃0 : α₃ = 0 := (smul_eq_zero.mp hc1).resolve_right hw₁0'
        subst hα₃0
        simp only [zero_smul, add_zero] at hu₂_eq
        have hu₁0_ne : (u₁₀ : E) ≠ 0 := fun h ↦ hw₁0' (by simp [← hxu₁, hu₁_eq, h])
        have hw₂0_ne : (w₂₀ : E) ≠ 0 := fun h ↦ hw₂_not_span (by simp [hw₂_eq, h])
        have hu₂0_ne : (u₂₀ : E) ≠ 0 := fun h ↦ hw₂0_ne (by
          have hu₂0 : u₂ = 0 := hu₂_eq.trans h
          have hw₂0 : w₂_raw = 0 := hxu₂.symm.trans (by rw [hu₂0, mul_zero])
          exact hw₂_eq.symm.trans hw₂0)
        have heq_prod : (w₁ : E) * (u₂₀ : E) = (u₁₀ : E) * (w₂₀ : E) :=
          (sub_eq_zero.mp hc0).symm
        rcases hV (w₁ : E) w₁.2 (u₂₀ : E) u₂₀.2 (u₁₀ : E) u₁₀.2 (w₂₀ : E) w₂₀.2
          hw₁0' hu₂0_ne hu₁0_ne hw₂0_ne heq_prod with ⟨h1u, _⟩ | ⟨h1w, _⟩
        · have hmem : (w₁ : E) ∈ Submodule.span F {(u₁₀ : E)} :=
            h1u ▸ Submodule.subset_span (Set.mem_singleton _)
          rcases Submodule.mem_span_singleton.mp hmem with ⟨β, hβ⟩
          have hmul : x * (u₁₀ : E) = algebraMap F E β * (u₁₀ : E) := by
            simpa [hu₁_eq, Algebra.smul_def, w₁] using hxu₁.trans hβ.symm
          exact hxF ⟨β, (mul_right_cancel₀ hu₁0_ne hmul).symm⟩
        · have hmem : w₂_raw ∈ Submodule.span F {(w₁_raw : E)} := by
            rw [hw₂_eq]
            exact h1w.symm ▸ Submodule.subset_span (Set.mem_singleton _)
          exact hw₂_not_span hmem
      · have hu₁_span : (u₁₀ : E) = (α₂⁻¹ * α₃) • (w₁ : E) := by
          have h1 : α₂ • (u₁₀ : E) = α₃ • (w₁ : E) := sub_eq_zero.mp hc1
          calc
            (u₁₀ : E) = α₂⁻¹ • (α₂ • (u₁₀ : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hα₂0, one_smul]
            _ = α₂⁻¹ • (α₃ • (w₁ : E)) := by rw [h1]
            _ = (α₂⁻¹ * α₃) • (w₁ : E) := by rw [smul_smul]
        have hu₁0_ne : (u₁₀ : E) ≠ 0 := fun h ↦ hw₁0' (by simp [← hxu₁, hu₁_eq, h])
        have hmul : x * (u₁₀ : E) = algebraMap F E (α₂⁻¹ * α₃)⁻¹ * (u₁₀ : E) := by
          have hne_sc : α₂⁻¹ * α₃ ≠ 0 := fun h ↦ hu₁0_ne (by simp [hu₁_span, h])
          calc
            x * (u₁₀ : E) = (w₁ : E) := by simpa [hu₁_eq, w₁] using hxu₁
            _ = (α₂⁻¹ * α₃)⁻¹ • ((α₂⁻¹ * α₃) • (w₁ : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hne_sc, one_smul]
            _ = algebraMap F E (α₂⁻¹ * α₃)⁻¹ * (u₁₀ : E) := by
              rw [← hu₁_span, Algebra.smul_def]
        exact hxF ⟨(α₂⁻¹ * α₃)⁻¹, (mul_right_cancel₀ hu₁0_ne hmul).symm⟩
    · simp only [zero_smul, add_zero] at hc1 hw₂_eq
      by_cases hα₁0 : α₁ = 0
      · subst hα₁0
        simp only [zero_smul, zero_sub, neg_eq_zero] at hc1
        have hα₃0 : α₃ = 0 := (smul_eq_zero.mp hc1).resolve_right hw₁0'
        subst hα₃0
        simp only [zero_smul, add_zero] at hu₁_eq hu₂_eq
        have hu₁0_ne : (u₁₀ : E) ≠ 0 := fun h ↦ hw₁0' (by simp [← hxu₁, hu₁_eq, h])
        have hw₂0_ne : (w₂₀ : E) ≠ 0 := fun h ↦ hw₂_not_span (by simp [hw₂_eq, h])
        have hu₂0_ne : (u₂₀ : E) ≠ 0 := fun h ↦ hw₂0_ne (by
          have hu₂0 : u₂ = 0 := hu₂_eq.trans h
          have hw₂0 : w₂_raw = 0 := hxu₂.symm.trans (by rw [hu₂0, mul_zero])
          exact hw₂_eq.symm.trans hw₂0)
        have heq_prod : (w₁ : E) * (u₂₀ : E) = (u₁₀ : E) * (w₂₀ : E) :=
          (sub_eq_zero.mp hc0).symm
        rcases hV (w₁ : E) w₁.2 (u₂₀ : E) u₂₀.2 (u₁₀ : E) u₁₀.2 (w₂₀ : E) w₂₀.2
          hw₁0' hu₂0_ne hu₁0_ne hw₂0_ne heq_prod with ⟨h1u, _⟩ | ⟨h1w, _⟩
        · have hmem : (w₁ : E) ∈ Submodule.span F {(u₁₀ : E)} :=
            h1u ▸ Submodule.subset_span (Set.mem_singleton _)
          rcases Submodule.mem_span_singleton.mp hmem with ⟨β, hβ⟩
          have hmul : x * (u₁₀ : E) = algebraMap F E β * (u₁₀ : E) := by
            simpa [hu₁_eq, Algebra.smul_def, w₁] using hxu₁.trans hβ.symm
          exact hxF ⟨β, (mul_right_cancel₀ hu₁0_ne hmul).symm⟩
        · have hmem : w₂_raw ∈ Submodule.span F {(w₁_raw : E)} := by
            rw [hw₂_eq]
            exact h1w.symm ▸ Submodule.subset_span (Set.mem_singleton _)
          exact hw₂_not_span hmem
      · have hw₂_span : (w₂₀ : E) = (α₁⁻¹ * α₃) • (w₁ : E) := by
          have h1 : α₁ • (w₂₀ : E) = α₃ • (w₁ : E) := sub_eq_zero.mp hc1
          calc
            (w₂₀ : E) = α₁⁻¹ • (α₁ • (w₂₀ : E)) := by
              rw [smul_smul, inv_mul_cancel₀ hα₁0, one_smul]
            _ = α₁⁻¹ • (α₃ • (w₁ : E)) := by rw [h1]
            _ = (α₁⁻¹ * α₃) • (w₁ : E) := by rw [smul_smul]
        apply hw₂_not_span
        rw [hw₂_eq, hw₂_span]
        exact Submodule.mem_span_singleton.mpr ⟨α₁⁻¹ * α₃, rfl⟩
  apply hv_not_roots
  rw [Finset.mem_biUnion]
  refine ⟨t, ht_mem, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
  exact heval0

/-- **Existence of Sidon Spaces over Finite Fields**: for any finite field extension $E / F$ and
every $k \ge 1$ with $4k \le [E : F]$, there exists a $k$-dimensional Sidon space $L \le E$ over
$F$. -/
theorem exists_isSidonSpace (F E : Type*) [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Module.finrank F E) :
    ∃ L : Submodule F E, Module.finrank F L = k ∧ IsSidonSpace F L := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact exists_isSidonSpace_one F E
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨V, hVdim, hVsidon⟩ := ih hm1 (by omega)
      obtain ⟨v, hvV, hV'sidon⟩ := exists_sidon_step hVsidon hm1 hVdim hk4
      refine ⟨V ⊔ Submodule.span F {v}, ?_, hV'sidon⟩
      rw [Submodule.finrank_sup_span_singleton hvV, hVdim]

end FiniteFieldExistence

section ConcreteWitnesses

/-- Concrete positive witness over $\mathbb{F}_2$: $\mathbb{F}_{2^5}$ contains a $2$-dimensional
Sidon space over $\mathbb{F}_2$. -/
theorem exists_isSidonSpace_zmod_two_galoisField_five :
    ∃ L : Submodule (ZMod 2) (GaloisField 2 5),
      Module.finrank (ZMod 2) L = 2 ∧ IsSidonSpace (ZMod 2) L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine exists_isSidonSpace_two (ZMod 2) (GaloisField 2 5) ?_
  rw [GaloisField.finrank 2 (by decide : 5 ≠ 0)]
  decide

/-- Concrete orbit code witness over $\mathbb{F}_2$: a $2$-dimensional Sidon space in
$\mathbb{F}_{2^5}$ generates a constant-dimension $2$ orbit cyclic subspace code of minimum
subspace distance at least $2$ and cardinality $31$. -/
theorem exists_orbitSubspaceCode_zmod_two_galoisField_five :
    ∃ C : Set (Submodule (ZMod 2) (GaloisField 2 5)),
      IsConstantDimCode 2 C ∧ IsMinDistCode 2 C ∧ C.ncard = 31 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  obtain ⟨L, hLdim, hLsidon⟩ := exists_isSidonSpace_zmod_two_galoisField_five
  have hk1 : 1 ≤ Module.finrank (ZMod 2) L := by omega
  refine ⟨orbitSubspaceCode (ZMod 2) L, isConstantDimCode_orbitSubspaceCode hLdim, ?_, ?_⟩
  · simpa using isMinDistCode_orbitSubspaceCode_of_isSidonSpace hLdim (by decide : 1 ≤ 2) hLsidon
  · rw [ncard_orbitSubspaceCode_of_isSidonSpace hk1 hLsidon,
      ← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide : 5 ≠ 0), ZMod.card]
    decide

/-- Concrete negative witness over $\mathbb{F}_2$: the full ambient extension field
$\top \le \mathbb{F}_{2^5}$ (of dimension $5$) is not a Sidon space. -/
theorem not_isSidonSpace_top_galoisField_five :
    ¬ IsSidonSpace (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 5)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  rw [isSidonSpace_iff_forall_finrank_inf_le_one]
  push Not
  let S : Finset (GaloisField 2 5) :=
    Finset.univ.image (algebraMap (ZMod 2) (GaloisField 2 5))
  have hScard : S.card < Fintype.card (GaloisField 2 5) := by
    calc
      S.card ≤ (Finset.univ : Finset (ZMod 2)).card := by
        dsimp only [S]
        exact Finset.card_image_le
      _ = 2 := by simp
      _ < 32 := by decide
      _ = Fintype.card (GaloisField 2 5) := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by decide : 5 ≠ 0)]
        norm_num
  have hnonempty : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (GaloisField 2 5)) ⊆ S :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card (GaloisField 2 5) ≤ S.card := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨x, hx_sdiff⟩ := hnonempty
  have hx_not_F : x ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 5)) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
      S] at hx_sdiff
    rintro ⟨c, rfl⟩
    exact hx_sdiff c rfl
  refine ⟨x, hx_not_F, ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ hx_not_F ⟨0, by simp [h]⟩
  have hmap : (⊤ : Submodule (ZMod 2) (GaloisField 2 5)).map
      (LinearMap.mulLeft (ZMod 2) x) = ⊤ := by
    ext y
    simp only [Submodule.mem_top, iff_true, Submodule.mem_map, LinearMap.mulLeft_apply, true_and]
    exact ⟨x⁻¹ * y, mul_inv_cancel_left₀ hx0 y⟩
  rw [hmap, inf_idem, finrank_top, GaloisField.finrank 2 (by decide : 5 ≠ 0)]
  decide

end ConcreteWitnesses

end SubspaceCode
