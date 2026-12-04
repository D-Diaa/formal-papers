module

public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.Localization

/-!
# Twist-Zero Localization and Homogeneous Prime Spectra

For a commutative ring `A` internally graded by a product `M × G` (`[AddCommMonoid M]` for twists
and `[AddCommGroup G]` for shifts) and a homogeneous multiplicative submonoid `S : Submonoid A`,
this module constructs the twist-zero localization subring `Localization.twistZeroSubring 𝒜 S` with
its induced `G`-grading `Localization.twistZeroGrading 𝒜 S`, and proves the twist-cofinal spectrum
homeomorphism and open immersion theorems:

1. **Twist-zero subring and `G`-grading**: `Localization.twistZeroSubring 𝒜 S : Subring
   (Localization S)` consisting of pure-twist fractions `a / s` (equivalently, additive combinations
   of same-twist fractions `a / s` with `a ∈ 𝒜 (m, d₁)` and `s ∈ S ∩ 𝒜 (m, d₂)`), together with
   `Localization.twistZeroGrading 𝒜 S` and its `GradedRing` instance (requiring no order or
   cancellativity hypothesis on `M`).
2. **Twist-cofinal spectrum homeomorphism**: when `[LinearOrder M] [IsOrderedCancelAddMonoid M]`
   and `S` is twist-cofinal (`∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)`), the canonical
   continuous map `HomogeneousSpectrum.twistZeroComap` is a topological embedding with range
   `{p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) p.asHomogeneousIdeal}`, yielding the
   homeomorphism `HomogeneousSpectrum.twistZeroHomeomorph`.
3. **Twist-cofinal principal open immersion**: when `S = Submonoid.powers f` is twist-cofinal for
   a homogeneous element `f : A` (e.g., `M = ℕ` and `f ∈ 𝒜 (1, d)`), `twistZeroComap` is an open
   embedding onto `basicOpen 𝒜 f` (`HomogeneousSpectrum.twistZeroComap_away_isOpenEmbedding`).

## Main declarations

- `Localization.twistZeroSubring`, `Localization.mem_twistZeroSubring_iff`,
  `Localization.mem_twistZeroSubring_iff_sum`, `Localization.mkTwistZero`,
  `Localization.twistZeroGrading`, `Localization.mem_twistZeroGrading_iff`,
  `Localization.instGradedRingTwistZeroGrading`, `HomogeneousSpectrum.twistZeroComapIdeal`,
  `HomogeneousSpectrum.twistZeroComap`, `HomogeneousSpectrum.mem_twistZeroComap_iff_of_mem`,
  `HomogeneousSpectrum.twistZeroComap_range`, `HomogeneousSpectrum.twistZeroComap_injective`,
  `HomogeneousSpectrum.twistZeroComap_isEmbedding`, `HomogeneousSpectrum.twistZeroHomeomorph`,
  `HomogeneousSpectrum.twistZeroComap_away_isOpenEmbedding`.
-/

@[expose] public section

open DirectSum SetLike Topology TopologicalSpace

/-! ### Twist-zero subring and `G`-grading -/

namespace Localization

section TwistZero

variable {M G σ A : Type*} [CommRing A] [AddCommMonoid M] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : M × G → σ) [GradedRing 𝒜] (S : Submonoid A)

/-- The `(m, d)`-homogeneous projection of any element lies in `𝒜 (m, d)`. -/
theorem proj_mem (i : M × G) (a : A) : GradedRing.proj 𝒜 i a ∈ 𝒜 i :=
  SetLike.coe_mem _

/-- A homogeneous element of `𝒜 (m, d)` has pure twist `m`. -/
theorem pure_of_mem {m : M} {d : G} {a : A} (ha : a ∈ 𝒜 (m, d)) :
    ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0 := fun m' d' hm' ↦ by
  rw [GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_ne 𝒜 ha (fun h ↦ hm' (congr_arg Prod.fst h).symm)

private lemma proj_pure_mul_left {m_h m : M} {d_h : G} {h a : A}
    (hh : h ∈ 𝒜 (m_h, d_h)) (ha : ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0)
    (d : G) :
    GradedRing.proj 𝒜 (m_h + m, d_h + d) (h * a) = h * GradedRing.proj 𝒜 (m, d) a := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.mul_sum, map_sum]
  by_cases hmem : (m, d) ∈ (DirectSum.decompose 𝒜 a).support
  · refine (Finset.sum_eq_single (m, d) (fun k hk hkne ↦ ?_) (fun hn ↦ absurd hmem hn)).trans ?_
    · have hkm : k.1 = m := by
        by_contra hne
        exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (ha k.1 k.2 hne))
      have hk2 : k.2 ≠ d := fun heq ↦ hkne (Prod.ext hkm heq)
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded hh (SetLike.coe_mem _))
        (fun heq ↦ hk2 (add_left_cancel (congr_arg Prod.snd heq)))
    · have hmul : h * (DirectSum.decompose 𝒜 a (m, d) : A) ∈ 𝒜 (m_h + m, d_h + d) := by
        simpa only [Prod.mk_add_mk] using
          SetLike.mul_mem_graded hh (SetLike.coe_mem (DirectSum.decompose 𝒜 a (m, d)))
      rw [GradedRing.proj_apply, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same 𝒜 hmul
  · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k.1 = m := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (ha k.1 k.2 hne))
    have hk2 : k.2 ≠ d := fun heq ↦ hmem ((Prod.ext hkm heq : k = (m, d)) ▸ hk)
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded hh (SetLike.coe_mem _))
      (fun heq ↦ hk2 (add_left_cancel (congr_arg Prod.snd heq)))

private lemma pure_mul_pure {m₁ m₂ : M} {a₁ a₂ : A}
    (ha₁ : ∀ m' d', m' ≠ m₁ → GradedRing.proj 𝒜 (m', d') a₁ = 0)
    (ha₂ : ∀ m' d', m' ≠ m₂ → GradedRing.proj 𝒜 (m', d') a₂ = 0) :
    ∀ m' d', m' ≠ m₁ + m₂ → GradedRing.proj 𝒜 (m', d') (a₁ * a₂) = 0 := by
  classical
  intro m' d' hm'
  rw [← DirectSum.sum_support_decompose 𝒜 a₁, ← DirectSum.sum_support_decompose 𝒜 a₂,
    Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
  have h1 : k₁.1 = m₁ := by
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hk₁) (Subtype.ext (ha₁ _ _ h))
  have h2 : k₂.1 = m₂ := by
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hk₂) (Subtype.ext (ha₂ _ _ h))
  rw [GradedRing.proj_apply]
  refine DirectSum.decompose_of_mem_ne 𝒜
    (SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)) fun heq ↦ hm' ?_
  have hfst := congr_arg Prod.fst heq
  simpa [h1, h2] using hfst.symm

/-- The twist-zero subring of `Localization S` for a product-graded ring `𝒜 : (M × G) → σ`:
elements expressible as fractions `a / s` where `s ∈ S ∩ 𝒜 (m, d)` and `a` has pure twist `m`
(equivalently, finite sums of fractions `a / s` with `a ∈ 𝒜 (m, d₁)` and `s ∈ S ∩ 𝒜 (m, d₂)`). -/
def twistZeroSubring : Subring (Localization S) where
  carrier := {z | ∃ (m : M) (d : G) (a : A) (s : S),
    (∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0) ∧
    (s : A) ∈ 𝒜 (m, d) ∧ z = Localization.mk a s}
  zero_mem' := ⟨0, 0, 0, 1, fun _ _ _ ↦ map_zero _, SetLike.one_mem_graded 𝒜,
    (Localization.mk_zero 1).symm⟩
  one_mem' := ⟨0, 0, 1, 1, pure_of_mem 𝒜 (SetLike.one_mem_graded 𝒜), SetLike.one_mem_graded 𝒜,
    Localization.mk_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨m₁, d₁, a₁, s₁, ha₁, hs₁, rfl⟩ ⟨m₂, d₂, a₂, s₂, ha₂, hs₂, rfl⟩
    exact ⟨m₁ + m₂, d₁ + d₂, (s₁ : A) * a₂ + (s₂ : A) * a₁, s₁ * s₂, fun m' d' hm' ↦ by
        rw [map_add, pure_mul_pure 𝒜 (pure_of_mem 𝒜 hs₁) ha₂ m' d' hm',
          pure_mul_pure 𝒜 (pure_of_mem 𝒜 hs₂) ha₁ m' d' (by rwa [add_comm]), add_zero],
      SetLike.mul_mem_graded hs₁ hs₂, Localization.add_mk a₁ s₁ a₂ s₂⟩
  neg_mem' := by
    rintro _ ⟨m, d, a, s, ha, hs, rfl⟩
    exact ⟨m, d, -a, s, fun m' d' hm' ↦ by rw [map_neg, ha m' d' hm', neg_zero], hs,
      Localization.neg_mk a s⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, d₁, a₁, s₁, ha₁, hs₁, rfl⟩ ⟨m₂, d₂, a₂, s₂, ha₂, hs₂, rfl⟩
    exact ⟨m₁ + m₂, d₁ + d₂, a₁ * a₂, s₁ * s₂, pure_mul_pure 𝒜 ha₁ ha₂,
      SetLike.mul_mem_graded hs₁ hs₂, Localization.mk_mul a₁ a₂ s₁ s₂⟩

/-- Membership characterization for `Localization.twistZeroSubring 𝒜 S`. -/
theorem mem_twistZeroSubring_iff (z : Localization S) :
    z ∈ twistZeroSubring 𝒜 S ↔
      ∃ (m : M) (d : G) (a : A) (s : S),
        (∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0) ∧
        (s : A) ∈ 𝒜 (m, d) ∧ z = Localization.mk a s := Iff.rfl

/-- An element of `Localization S` lies in `twistZeroSubring 𝒜 S` if and only if it belongs to
the additive subgroup generated by fractions `mk a s` with `a ∈ 𝒜 (m, d₁)` and `s ∈ S ∩ 𝒜 (m, d₂)`
having matching twist `m`. -/
theorem mem_twistZeroSubring_iff_sum (z : Localization S) :
    z ∈ twistZeroSubring 𝒜 S ↔
      z ∈ AddSubgroup.closure {w : Localization S |
        ∃ (m : M) (d₁ d₂ : G) (a : A) (s : S),
          a ∈ 𝒜 (m, d₁) ∧ (s : A) ∈ 𝒜 (m, d₂) ∧ w = Localization.mk a s} := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨m, d, a, s, ha, hs, rfl⟩ := hz
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 a, Localization.mk_sum]
    refine sum_mem fun k hk ↦ AddSubgroup.subset_closure ?_
    have hkm : k.1 = m := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (ha k.1 k.2 hne))
    exact ⟨m, k.2, d, _, s, hkm ▸ SetLike.coe_mem _, hs, rfl⟩
  · refine AddSubgroup.closure_induction (p := fun w _ ↦ w ∈ twistZeroSubring 𝒜 S) ?_
      (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun _ _ hx ↦ neg_mem hx) hz
    rintro _ ⟨m, d₁, d₂, a, s, ha, hs, rfl⟩
    exact ⟨m, d₂, a, s, pure_of_mem 𝒜 ha, hs, rfl⟩

/-- Constructor placing a same-twist fraction `mk a s` (`a ∈ 𝒜 (m, d₁)`, `s ∈ S ∩ 𝒜 (m, d₂)`) into
`twistZeroSubring 𝒜 S`. -/
def mkTwistZero {m : M} {d₁ d₂ : G} (a : A) (ha : a ∈ 𝒜 (m, d₁)) (s : S)
    (hs : (s : A) ∈ 𝒜 (m, d₂)) : twistZeroSubring 𝒜 S :=
  ⟨Localization.mk a s, ⟨m, d₂, a, s, pure_of_mem 𝒜 ha, hs, rfl⟩⟩

@[simp, grind =]
theorem coe_mkTwistZero {m : M} {d₁ d₂ : G} (a : A) (ha : a ∈ 𝒜 (m, d₁)) (s : S)
    (hs : (s : A) ∈ 𝒜 (m, d₂)) :
    (mkTwistZero 𝒜 S a ha s hs : Localization S) = Localization.mk a s := rfl

/-- The `G`-grading on `twistZeroSubring 𝒜 S`: degree `g : G` consists of fractions `mk a s` with
`a ∈ 𝒜 (m, g + d)` and `s ∈ S ∩ 𝒜 (m, d)` for some `m : M` and `d : G`. -/
def twistZeroGrading (g : G) : AddSubgroup (twistZeroSubring 𝒜 S) where
  carrier := {z | ∃ (m : M) (d : G) (a : A) (s : S),
    a ∈ 𝒜 (m, g + d) ∧ (s : A) ∈ 𝒜 (m, d) ∧ (z : Localization S) = Localization.mk a s}
  zero_mem' := ⟨0, 0, 0, 1, zero_mem _, SetLike.one_mem_graded 𝒜, (Localization.mk_zero 1).symm⟩
  add_mem' := by
    rintro z₁ z₂ ⟨m₁, d₁, a₁, s₁, ha₁, hs₁, hz₁⟩ ⟨m₂, d₂, a₂, s₂, ha₂, hs₂, hz₂⟩
    refine ⟨m₁ + m₂, d₁ + d₂, (s₁ : A) * a₂ + (s₂ : A) * a₁, s₁ * s₂, add_mem
      ((Prod.ext rfl (by dsimp; abel) : (m₁, d₁) + (m₂, g + d₂) = (m₁ + m₂, g + (d₁ + d₂))) ▸
        SetLike.mul_mem_graded hs₁ ha₂)
      ((Prod.ext (add_comm _ _) (by dsimp; abel) :
          (m₂, d₂) + (m₁, g + d₁) = (m₁ + m₂, g + (d₁ + d₂))) ▸
        SetLike.mul_mem_graded hs₂ ha₁),
      SetLike.mul_mem_graded hs₁ hs₂, ?_⟩
    change (z₁ : Localization S) + (z₂ : Localization S) = _
    rw [hz₁, hz₂, Localization.add_mk]
  neg_mem' := by
    rintro z ⟨m, d, a, s, ha, hs, hz⟩
    refine ⟨m, d, -a, s, neg_mem ha, hs, ?_⟩
    change -(z : Localization S) = _
    rw [hz, Localization.neg_mk]

@[simp, grind =]
theorem mem_twistZeroGrading_iff (g : G) (z : twistZeroSubring 𝒜 S) :
    z ∈ twistZeroGrading 𝒜 S g ↔
      ∃ (m : M) (d : G) (a : A) (s : S),
        a ∈ 𝒜 (m, g + d) ∧ (s : A) ∈ 𝒜 (m, d) ∧ (z : Localization S) = Localization.mk a s :=
  Iff.rfl

/-- Multiplicative `G`-grading structure on `twistZeroGrading 𝒜 S`. -/
instance instGradedMonoidTwistZeroGrading : SetLike.GradedMonoid (twistZeroGrading 𝒜 S) where
  one_mem := by
    have h1 : (1 : A) ∈ 𝒜 (0, 0) := SetLike.one_mem_graded 𝒜
    exact ⟨0, 0, 1, 1, by simpa only [add_zero] using h1, h1, Localization.mk_one.symm⟩
  mul_mem g₁ g₂ _ _ := by
    rintro ⟨m₁, d₁, a₁, s₁, ha₁, hs₁, hz₁⟩ ⟨m₂, d₂, a₂, s₂, ha₂, hs₂, hz₂⟩
    refine ⟨m₁ + m₂, d₁ + d₂, a₁ * a₂, s₁ * s₂,
      (Prod.ext rfl (by dsimp; abel) :
        (m₁, g₁ + d₁) + (m₂, g₂ + d₂) = (m₁ + m₂, g₁ + g₂ + (d₁ + d₂))) ▸
        SetLike.mul_mem_graded ha₁ ha₂,
      SetLike.mul_mem_graded hs₁ hs₂, ?_⟩
    change _ * _ = _
    rw [hz₁, hz₂, Localization.mk_mul]

private lemma twistZero_mk_proj_eq [hS : S.IsHomogeneous 𝒜]
    {m₁ m₂ : M} {d₁ d₂ : G} {a₁ a₂ : A} {s₁ s₂ : S}
    (ha₁ : ∀ m' d', m' ≠ m₁ → GradedRing.proj 𝒜 (m', d') a₁ = 0)
    (ha₂ : ∀ m' d', m' ≠ m₂ → GradedRing.proj 𝒜 (m', d') a₂ = 0)
    (hs₁ : (s₁ : A) ∈ 𝒜 (m₁, d₁)) (hs₂ : (s₂ : A) ∈ 𝒜 (m₂, d₂))
    (heq : Localization.mk a₁ s₁ = Localization.mk a₂ s₂) (g : G) :
    Localization.mk (GradedRing.proj 𝒜 (m₁, g + d₁) a₁) s₁ =
      Localization.mk (GradedRing.proj 𝒜 (m₂, g + d₂) a₂) s₂ := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at heq ⊢
  obtain ⟨c, hc⟩ := heq
  obtain ⟨⟨mc, dc⟩, hdc⟩ := hS.isHomogeneousElem c.2
  refine ⟨c, ?_⟩
  have h1 : (c : A) * (s₂ : A) ∈ 𝒜 (mc + m₂, dc + d₂) := SetLike.mul_mem_graded hdc hs₂
  have h2 : (c : A) * (s₁ : A) ∈ 𝒜 (mc + m₁, dc + d₁) := SetLike.mul_mem_graded hdc hs₁
  have hdeg : (mc + m₂ + m₁, dc + d₂ + (g + d₁)) = (mc + m₁ + m₂, dc + d₁ + (g + d₂)) :=
    Prod.ext (by rw [add_assoc, add_comm m₂ m₁, ← add_assoc]) (by dsimp; abel)
  have hmul : ((c : A) * (s₂ : A)) * a₁ = ((c : A) * (s₁ : A)) * a₂ := by
    simpa [mul_assoc] using hc
  have hproj := congr_arg (GradedRing.proj 𝒜 (mc + m₂ + m₁, dc + d₂ + (g + d₁))) hmul
  rw [proj_pure_mul_left 𝒜 h1 ha₁ (g + d₁), hdeg,
    proj_pure_mul_left 𝒜 h2 ha₂ (g + d₂)] at hproj
  simpa [mul_assoc] using hproj

/-- Direct-sum decomposition map `twistZeroSubring 𝒜 S → ⨁ g, twistZeroGrading 𝒜 S g`. -/
noncomputable def twistZeroDecompose (z : twistZeroSubring 𝒜 S) :
    ⨁ g : G, twistZeroGrading 𝒜 S g := by
  classical
  have hz := (mem_twistZeroSubring_iff 𝒜 S z).mp z.2
  let m := hz.choose
  let d := hz.choose_spec.choose
  let a := hz.choose_spec.choose_spec.choose
  let s := hz.choose_spec.choose_spec.choose_spec.choose
  have hspec := hz.choose_spec.choose_spec.choose_spec.choose_spec
  exact ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
    DirectSum.of (fun g ↦ twistZeroGrading 𝒜 S g) (k.2 - d)
      ⟨mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, k.2) a) (proj_mem 𝒜 (m, k.2) a) s hspec.2.1,
        (mem_twistZeroGrading_iff 𝒜 S _ _).mpr
          ⟨m, d, GradedRing.proj 𝒜 (m, k.2) a, s, by simp [sub_add_cancel], hspec.2.1, rfl⟩⟩

/-- Evaluating `twistZeroDecompose` on `z = mk a s` (with `a` pure of twist `m`, `s ∈ 𝒜 (m, d)`)
yields `mk (proj 𝒜 (m, g + d) a) s` in degree `g`. -/
theorem twistZeroDecompose_apply [S.IsHomogeneous 𝒜] (z : twistZeroSubring 𝒜 S)
    {m : M} {d : G} {a : A} {s : S}
    (ha : ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0)
    (hs : (s : A) ∈ 𝒜 (m, d)) (hz : (z : Localization S) = Localization.mk a s) (g : G) :
    ((twistZeroDecompose 𝒜 S z g : twistZeroSubring 𝒜 S) : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (m, g + d) a) s := by
  classical
  dsimp only [twistZeroDecompose]
  have hz₀ := (mem_twistZeroSubring_iff 𝒜 S z).mp z.2
  set m₀ := hz₀.choose
  set d₀ := hz₀.choose_spec.choose
  set a₀ := hz₀.choose_spec.choose_spec.choose
  set s₀ := hz₀.choose_spec.choose_spec.choose_spec.choose
  have hspec := hz₀.choose_spec.choose_spec.choose_spec.choose_spec
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
  have hterm : ∑ k ∈ (DirectSum.decompose 𝒜 a₀).support,
      (((DirectSum.of (fun g' ↦ twistZeroGrading 𝒜 S g') (k.2 - d₀)
        ⟨mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m₀, k.2) a₀) (proj_mem 𝒜 (m₀, k.2) a₀) s₀ hspec.2.1,
          (mem_twistZeroGrading_iff 𝒜 S _ _).mpr
            ⟨m₀, d₀, GradedRing.proj 𝒜 (m₀, k.2) a₀, s₀, by simp [sub_add_cancel],
              hspec.2.1, rfl⟩⟩ g :
        twistZeroGrading 𝒜 S g) : twistZeroSubring 𝒜 S) : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (m₀, g + d₀) a₀) s₀ := by
    by_cases hmem : (m₀, g + d₀) ∈ (DirectSum.decompose 𝒜 a₀).support
    · refine (Finset.sum_eq_single (m₀, g + d₀) (fun k hk hkne ↦ ?_)
        (fun hn ↦ absurd hmem hn)).trans ?_
      · have hkm : k.1 = m₀ := by
          by_contra hne
          exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (hspec.1 k.1 k.2 hne))
        have hne : g ≠ k.2 - d₀ := fun h ↦ hkne (Prod.ext hkm (eq_add_of_sub_eq h.symm))
        rw [DirectSum.of_eq_of_ne _ _ _ hne, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      · rw [DirectSum.coe_of_apply]
        simp [add_sub_cancel_right]
    · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero,
        Localization.mk_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k.1 = m₀ := by
        by_contra hne
        exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (hspec.1 k.1 k.2 hne))
      have hne : g ≠ k.2 - d₀ := fun h ↦
        hmem ((Prod.ext hkm (eq_add_of_sub_eq h.symm) : k = (m₀, g + d₀)) ▸ hk)
      rw [DirectSum.of_eq_of_ne _ _ _ hne, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  rw [hterm]
  exact twistZero_mk_proj_eq 𝒜 S hspec.1 ha hspec.2.1 hs (hspec.2.2.symm.trans hz) g

private lemma twistZeroDecompose_add [S.IsHomogeneous 𝒜] (z₁ z₂ : twistZeroSubring 𝒜 S) :
    twistZeroDecompose 𝒜 S (z₁ + z₂) = twistZeroDecompose 𝒜 S z₁ + twistZeroDecompose 𝒜 S z₂ := by
  obtain ⟨m₁, d₁, a₁, s₁, ha₁, hs₁, hz₁⟩ := (mem_twistZeroSubring_iff 𝒜 S z₁).mp z₁.2
  obtain ⟨m₂, d₂, a₂, s₂, ha₂, hs₂, hz₂⟩ := (mem_twistZeroSubring_iff 𝒜 S z₂).mp z₂.2
  have hsum_pure : ∀ m' d', m' ≠ m₁ + m₂ →
      GradedRing.proj 𝒜 (m', d') ((s₁ : A) * a₂ + (s₂ : A) * a₁) = 0 := fun m' d' hm' ↦ by
    rw [map_add, pure_mul_pure 𝒜 (pure_of_mem 𝒜 hs₁) ha₂ m' d' hm',
      pure_mul_pure 𝒜 (pure_of_mem 𝒜 hs₂) ha₁ m' d' (by rwa [add_comm]), add_zero]
  have hz12 : ((z₁ + z₂ : twistZeroSubring 𝒜 S) : Localization S) =
      Localization.mk ((s₁ : A) * a₂ + (s₂ : A) * a₁) (s₁ * s₂) := by
    change (z₁ : Localization S) + (z₂ : Localization S) = _
    rw [hz₁, hz₂, Localization.add_mk]
  ext g
  change (((twistZeroDecompose 𝒜 S (z₁ + z₂) g : twistZeroGrading 𝒜 S g) :
      twistZeroSubring 𝒜 S) : Localization S) =
    (((twistZeroDecompose 𝒜 S z₁ g : twistZeroGrading 𝒜 S g) :
      twistZeroSubring 𝒜 S) : Localization S) +
    (((twistZeroDecompose 𝒜 S z₂ g : twistZeroGrading 𝒜 S g) :
      twistZeroSubring 𝒜 S) : Localization S)
  rw [twistZeroDecompose_apply 𝒜 S (z₁ + z₂) hsum_pure (SetLike.mul_mem_graded hs₁ hs₂) hz12 g,
    twistZeroDecompose_apply 𝒜 S z₁ ha₁ hs₁ hz₁ g,
    twistZeroDecompose_apply 𝒜 S z₂ ha₂ hs₂ hz₂ g, map_add, Localization.add_mk]
  have h1 : (m₁ + m₂, g + (d₁ + d₂)) = (m₁ + m₂, d₁ + (g + d₂)) := Prod.ext rfl (by dsimp; abel)
  have h2 : (m₁ + m₂, g + (d₁ + d₂)) = (m₂ + m₁, d₂ + (g + d₁)) :=
    Prod.ext (add_comm _ _) (by dsimp; abel)
  rw [h1, proj_pure_mul_left 𝒜 hs₁ ha₂ (g + d₂), ← h1, h2, proj_pure_mul_left 𝒜 hs₂ ha₁ (g + d₁)]

/-- Internal `G`-graded direct-sum decomposition of `twistZeroSubring 𝒜 S`. -/
noncomputable instance instDecompositionTwistZeroGrading [S.IsHomogeneous 𝒜] :
    DirectSum.Decomposition (twistZeroGrading 𝒜 S) where
  decompose' := twistZeroDecompose 𝒜 S
  left_inv z := by
    classical
    apply Subtype.ext
    dsimp only [twistZeroDecompose]
    have hz₀ := (mem_twistZeroSubring_iff 𝒜 S z).mp z.2
    set m₀ := hz₀.choose
    set d₀ := hz₀.choose_spec.choose
    set a₀ := hz₀.choose_spec.choose_spec.choose
    set s₀ := hz₀.choose_spec.choose_spec.choose_spec.choose
    have hspec := hz₀.choose_spec.choose_spec.choose_spec.choose_spec
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [DirectSum.coeAddMonoidHom_of, coe_mkTwistZero]
    rw [← Localization.mk_sum]
    refine (congr_arg (fun x ↦ Localization.mk x s₀) ?_).trans hspec.2.2.symm
    change ∑ k ∈ (DirectSum.decompose 𝒜 a₀).support, GradedRing.proj 𝒜 (m₀, k.2) a₀ = a₀
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a₀]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k.1 = m₀ := by
      by_contra hne
      exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (hspec.1 k.1 k.2 hne))
    rw [GradedRing.proj_apply, ← hkm]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      ext g
      change (((twistZeroDecompose 𝒜 S 0 g : twistZeroGrading 𝒜 S g) :
        twistZeroSubring 𝒜 S) : Localization S) = 0
      rw [twistZeroDecompose_apply 𝒜 S 0 (m := 0) (d := 0) (a := 0) (s := 1)
        (fun _ _ _ ↦ map_zero _) (SetLike.one_mem_graded 𝒜) (Localization.mk_zero 1).symm g,
        map_zero, Localization.mk_zero]
    | of g₀ z =>
      rcases z with ⟨z, hz_mem⟩
      obtain ⟨m, d, a, s, ha, hs, hz⟩ := (mem_twistZeroGrading_iff 𝒜 S g₀ z).mp hz_mem
      rw [DirectSum.coeAddMonoidHom_of]
      ext g
      change (((twistZeroDecompose 𝒜 S z g : twistZeroGrading 𝒜 S g) :
          twistZeroSubring 𝒜 S) : Localization S) =
        (((DirectSum.of (fun g' ↦ twistZeroGrading 𝒜 S g') g₀ ⟨z, hz_mem⟩ g :
          twistZeroGrading 𝒜 S g) : twistZeroSubring 𝒜 S) : Localization S)
      rw [twistZeroDecompose_apply 𝒜 S z (pure_of_mem 𝒜 ha) hs hz g, GradedRing.proj_apply]
      by_cases hgg : g₀ = g
      · subst hgg
        rw [DirectSum.decompose_of_mem_same 𝒜 ha, DirectSum.of_eq_same, ← hz]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 ha
            (fun h ↦ hgg (add_right_cancel (congr_arg Prod.snd h))),
          Localization.mk_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hgg), ZeroMemClass.coe_zero,
          ZeroMemClass.coe_zero]
    | add x y hx hy =>
      rw [map_add, twistZeroDecompose_add, hx, hy]

/-- Induced `GradedRing` instance on `twistZeroGrading 𝒜 S` over `twistZeroSubring 𝒜 S`. -/
noncomputable instance instGradedRingTwistZeroGrading [S.IsHomogeneous 𝒜] :
    GradedRing (twistZeroGrading 𝒜 S) where

/-- Evaluating `DirectSum.decompose (twistZeroGrading 𝒜 S)` on `z = mk a s` yields
`mk (proj 𝒜 (m, g + d) a) s` in degree `g`. -/
theorem decompose_twistZeroGrading_apply [S.IsHomogeneous 𝒜] (z : twistZeroSubring 𝒜 S)
    {m : M} {d : G} {a : A} {s : S}
    (ha : ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0)
    (hs : (s : A) ∈ 𝒜 (m, d)) (hz : (z : Localization S) = Localization.mk a s) (g : G) :
    (((DirectSum.decompose (twistZeroGrading 𝒜 S) z g : twistZeroGrading 𝒜 S g) :
        twistZeroSubring 𝒜 S) : Localization S) =
      Localization.mk (GradedRing.proj 𝒜 (m, g + d) a) s :=
  twistZeroDecompose_apply 𝒜 S z ha hs hz g

end TwistZero

end Localization

/-! ### Twist-cofinal homeomorphism for homogeneous prime spectra -/

namespace HomogeneousSpectrum

section TwistProj

variable {M G σ A : Type*} [CommRing A] [AddCommMonoid M] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : M × G → σ) [GradedRing 𝒜]

private noncomputable def twistProj (m : M) (a : A) : A := by
  classical
  exact ∑ k ∈ (DirectSum.decompose 𝒜 a).support.filter (fun k ↦ k.1 = m),
    (DirectSum.decompose 𝒜 a k : A)

private lemma twistProj_pure (m : M) (a : A) :
    ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') (twistProj 𝒜 m a) = 0 := by
  classical
  intro m' d' hm'
  dsimp only [twistProj]
  rw [map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k.1 = m := (Finset.mem_filter.mp hk).2
  rw [GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _)
    (fun h ↦ hm' (hkm ▸ (congr_arg Prod.fst h).symm))

private lemma proj_twistProj_same (m : M) (d : G) (a : A) :
    GradedRing.proj 𝒜 (m, d) (twistProj 𝒜 m a) = GradedRing.proj 𝒜 (m, d) a := by
  classical
  dsimp only [twistProj]
  rw [map_sum]
  by_cases hmem : (m, d) ∈ (DirectSum.decompose 𝒜 a).support
  · have hmem' : (m, d) ∈ (DirectSum.decompose 𝒜 a).support.filter (fun k ↦ k.1 = m) :=
      Finset.mem_filter.mpr ⟨hmem, rfl⟩
    refine (Finset.sum_eq_single (m, d) (fun k _ hkne ↦ by
        rw [GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) hkne)
      (fun hn ↦ absurd hmem' hn)).trans ?_
    rw [GradedRing.proj_apply, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem _)
  · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hmem, ZeroMemClass.coe_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _)
      (fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hk).1))

private lemma twistProj_of_pure {m₀ m : M} {a : A}
    (ha : ∀ m' d', m' ≠ m₀ → GradedRing.proj 𝒜 (m', d') a = 0) :
    twistProj 𝒜 m a = if m = m₀ then a else 0 := by
  apply (DirectSum.decompose 𝒜).injective
  ext ⟨m', d'⟩
  change GradedRing.proj 𝒜 (m', d') (twistProj 𝒜 m a) =
    GradedRing.proj 𝒜 (m', d') (if m = m₀ then a else 0)
  split_ifs with h
  · rcases h with rfl
    by_cases hm' : m' = m
    · rcases hm' with rfl; exact proj_twistProj_same 𝒜 m' d' a
    · rw [twistProj_pure 𝒜 m a m' d' hm', ha m' d' hm']
  · rw [map_zero]
    by_cases hm' : m' = m
    · rcases hm' with rfl; rw [proj_twistProj_same 𝒜 m' d' a, ha m' d' h]
    · exact twistProj_pure 𝒜 m a m' d' hm'

private lemma twistProj_add (m : M) (a b : A) :
    twistProj 𝒜 m (a + b) = twistProj 𝒜 m a + twistProj 𝒜 m b := by
  apply (DirectSum.decompose 𝒜).injective
  ext ⟨m', d'⟩
  change GradedRing.proj 𝒜 (m', d') (twistProj 𝒜 m (a + b)) =
    GradedRing.proj 𝒜 (m', d') (twistProj 𝒜 m a + twistProj 𝒜 m b)
  rw [map_add]
  by_cases hm' : m' = m
  · rcases hm' with rfl; simp only [proj_twistProj_same, map_add]
  · simp only [twistProj_pure 𝒜 m _ m' d' hm', add_zero]

private lemma twistProj_sum {α : Type*} (m : M) (t : Finset α) (f : α → A) :
    twistProj 𝒜 m (∑ i ∈ t, f i) = ∑ i ∈ t, twistProj 𝒜 m (f i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simpa using twistProj_of_pure 𝒜 (m₀ := m) (m := m) (a := 0) (fun _ _ _ ↦ map_zero _)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, twistProj_add, ih]

private lemma sum_twistProj {s : Finset M} {a : A}
    (hs : ∀ m d, m ∉ s → GradedRing.proj 𝒜 (m, d) a = 0) :
    ∑ m ∈ s, twistProj 𝒜 m a = a := by
  apply (DirectSum.decompose 𝒜).injective
  ext ⟨m, d⟩
  change GradedRing.proj 𝒜 (m, d) (∑ m' ∈ s, twistProj 𝒜 m' a) = GradedRing.proj 𝒜 (m, d) a
  rw [map_sum]
  by_cases hm : m ∈ s
  · rw [Finset.sum_eq_single m (fun m' _ hne ↦ twistProj_pure 𝒜 m' a m d (Ne.symm hne))
      (fun hn ↦ absurd hm hn), proj_twistProj_same]
  · rw [hs m d hm]
    exact Finset.sum_eq_zero fun m' hm' ↦ twistProj_pure 𝒜 m' a m d (fun h ↦ hm (h ▸ hm'))

private lemma twistProj_mul {sa sb : Finset M} {a b : A}
    (hsa : ∀ m d, m ∉ sa → GradedRing.proj 𝒜 (m, d) a = 0)
    (hsb : ∀ m d, m ∉ sb → GradedRing.proj 𝒜 (m, d) b = 0) (m₀ : M) :
    twistProj 𝒜 m₀ (a * b) =
      ∑ ij ∈ (sa ×ˢ sb).filter (fun ij ↦ ij.1 + ij.2 = m₀),
        twistProj 𝒜 ij.1 a * twistProj 𝒜 ij.2 b := by
  conv_lhs => rw [← sum_twistProj 𝒜 hsa, ← sum_twistProj 𝒜 hsb, Finset.sum_mul, twistProj_sum]
  have hinner : ∀ i ∈ sa, twistProj 𝒜 m₀ (twistProj 𝒜 i a * ∑ j ∈ sb, twistProj 𝒜 j b) =
      ∑ j ∈ sb, if m₀ = i + j then twistProj 𝒜 i a * twistProj 𝒜 j b else 0 := fun i _ ↦ by
    rw [Finset.mul_sum, twistProj_sum]
    exact Finset.sum_congr rfl fun j _ ↦ twistProj_of_pure 𝒜
      (Localization.pure_mul_pure 𝒜 (twistProj_pure 𝒜 i a) (twistProj_pure 𝒜 j b))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases h : ij.1 + ij.2 = m₀ <;> simp [h, Ne.symm]

private lemma mkTwistZero_mem_iff_of_same_twist (S : Submonoid A)
    {q : Ideal (Localization.twistZeroSubring 𝒜 S)}
    {m : M} {d₁ d₂ d₂' : G} {a : A} (ha : a ∈ 𝒜 (m, d₁))
    {s₁ s₂ : S} (hs₁ : (s₁ : A) ∈ 𝒜 (m, d₂)) (hs₂ : (s₂ : A) ∈ 𝒜 (m, d₂')) :
    Localization.mkTwistZero 𝒜 S a ha s₁ hs₁ ∈ q ↔
      Localization.mkTwistZero 𝒜 S a ha s₂ hs₂ ∈ q := by
  have hmul : ∀ {d_a d_b : G} {t₁ t₂ : S} (ht₁ : (t₁ : A) ∈ 𝒜 (m, d_a))
      (ht₂ : (t₂ : A) ∈ 𝒜 (m, d_b)),
      Localization.mkTwistZero 𝒜 S a ha t₁ ht₁ *
        Localization.mkTwistZero 𝒜 S (t₁ : A) ht₁ t₂ ht₂ =
        Localization.mkTwistZero 𝒜 S a ha t₂ ht₂ := fun {d_a d_b t₁ t₂} ht₁ ht₂ ↦ by
    apply Subtype.ext
    change Localization.mk a t₁ * Localization.mk (t₁ : A) t₂ = Localization.mk a t₂
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm, mul_left_comm]⟩
  exact ⟨fun h ↦ hmul hs₁ hs₂ ▸ q.mul_mem_right _ h,
    fun h ↦ hmul hs₂ hs₁ ▸ q.mul_mem_right _ h⟩

end TwistProj

section TwistZeroComap

variable {M G σ A : Type*} [CommRing A]
  [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  [AddCommGroup G] [DecidableEq G]
  [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : M × G → σ) [GradedRing 𝒜] (S : Submonoid A) [hS : S.IsHomogeneous 𝒜]

/-- The homogeneous ideal of `A` corresponding to a homogeneous prime `q` of the twist-zero
localization `Localization.twistZeroSubring 𝒜 S`. -/
def twistZeroComapIdeal (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) : HomogeneousIdeal 𝒜 where
  carrier := {a : A | ∀ (m : M) (d₁ : G) (s : S) (d₂ : G) (hs : (s : A) ∈ 𝒜 (m, d₂)),
    Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) a) (Localization.proj_mem 𝒜 (m, d₁) a)
      s hs ∈ q.asHomogeneousIdeal}
  zero_mem' m d₁ s d₂ hs :=
    (Subtype.ext (by simp [Localization.mk_zero]) :
      Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) 0)
        (Localization.proj_mem 𝒜 (m, d₁) 0) s hs = 0) ▸ q.asHomogeneousIdeal.toIdeal.zero_mem
  add_mem' {a b} ha hb m d₁ s d₂ hs := by
    have hadd : Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) (a + b))
        (Localization.proj_mem 𝒜 (m, d₁) (a + b)) s hs =
        Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) a)
            (Localization.proj_mem 𝒜 (m, d₁) a) s hs +
          Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) b)
            (Localization.proj_mem 𝒜 (m, d₁) b) s hs := by
      apply Subtype.ext
      change Localization.mk _ s = Localization.mk _ s + Localization.mk _ s
      rw [map_add, Localization.add_mk_self]
    exact hadd ▸ q.asHomogeneousIdeal.toIdeal.add_mem (ha m d₁ s d₂ hs) (hb m d₁ s d₂ hs)
  smul_mem' r a ha m d₁ s d₂ hs := by
    classical
    have hsum : Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁) (r • a))
        (Localization.proj_mem 𝒜 (m, d₁) (r • a)) s hs =
        ∑ k ∈ (DirectSum.decompose 𝒜 r).support, ∑ l ∈ (DirectSum.decompose 𝒜 a).support,
          Localization.mkTwistZero 𝒜 S
            (GradedRing.proj 𝒜 (m, d₁)
              ((DirectSum.decompose 𝒜 r k : A) * (DirectSum.decompose 𝒜 a l : A)))
            (Localization.proj_mem 𝒜 (m, d₁) _) s hs := by
      apply Subtype.ext
      rw [Localization.coe_mkTwistZero, AddSubmonoidClass.coe_finsetSum]
      simp only [AddSubmonoidClass.coe_finsetSum, Localization.coe_mkTwistZero]
      conv_lhs =>
        rw [smul_eq_mul, ← DirectSum.sum_support_decompose 𝒜 r,
          ← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_mul, map_sum, Localization.mk_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Localization.mk_sum]
    rw [hsum]
    refine q.asHomogeneousIdeal.toIdeal.sum_mem fun k _ ↦
      q.asHomogeneousIdeal.toIdeal.sum_mem fun l _ ↦ ?_
    have hmul : (DirectSum.decompose 𝒜 r k : A) * (DirectSum.decompose 𝒜 a l : A) ∈ 𝒜 (k + l) :=
      SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
    by_cases hkl : k + l = (m, d₁)
    · obtain ⟨sr, dr, hsr⟩ := hS_cofinal k.1
      obtain ⟨sa, da, hsa⟩ := hS_cofinal l.1
      have hkm : k.1 + l.1 = m := congr_arg Prod.fst hkl
      have hsra : ((sr * sa : S) : A) ∈ 𝒜 (m, dr + da) :=
        (Prod.ext hkm rfl : (k.1 + l.1, dr + da) = (m, dr + da)) ▸ SetLike.mul_mem_graded hsr hsa
      rw [mkTwistZero_mem_iff_of_same_twist 𝒜 S (Localization.proj_mem 𝒜 (m, d₁) _) hs hsra]
      have hprod : Localization.mkTwistZero 𝒜 S
          (GradedRing.proj 𝒜 (m, d₁)
            ((DirectSum.decompose 𝒜 r k : A) * (DirectSum.decompose 𝒜 a l : A)))
          (Localization.proj_mem 𝒜 (m, d₁) _) (sr * sa) hsra =
          Localization.mkTwistZero 𝒜 S (DirectSum.decompose 𝒜 r k : A) (SetLike.coe_mem _) sr hsr *
            Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 l a)
              (Localization.proj_mem 𝒜 l a) sa hsa := by
        apply Subtype.ext
        change Localization.mk _ (sr * sa) = Localization.mk _ sr * Localization.mk _ sa
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (hkl ▸ hmul),
          GradedRing.proj_apply, Localization.mk_mul]
      exact hprod ▸ q.asHomogeneousIdeal.toIdeal.mul_mem_left _ (ha l.1 l.2 sa da hsa)
    · exact (Subtype.ext (by
          change Localization.mk _ s = 0
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmul hkl,
            Localization.mk_zero]) :
        Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, d₁)
            ((DirectSum.decompose 𝒜 r k : A) * (DirectSum.decompose 𝒜 a l : A)))
          (Localization.proj_mem 𝒜 (m, d₁) _) s hs = 0) ▸ q.asHomogeneousIdeal.toIdeal.zero_mem
  is_homogeneous' := by
    rintro ⟨m₀, d₀⟩ a ha m d₁ s d₂ hs
    by_cases heq : (m₀, d₀) = (m, d₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hp : GradedRing.proj 𝒜 (m₀, d₀) (DirectSum.decompose 𝒜 a (m₀, d₀) : A) =
          GradedRing.proj 𝒜 (m₀, d₀) a := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem _),
          GradedRing.proj_apply]
      exact (Subtype.ext (by simp [hp]) :
        Localization.mkTwistZero 𝒜 S
          (GradedRing.proj 𝒜 (m₀, d₀) (DirectSum.decompose 𝒜 a (m₀, d₀) : A))
          (Localization.proj_mem 𝒜 (m₀, d₀) _) s hs =
        Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m₀, d₀) a)
          (Localization.proj_mem 𝒜 (m₀, d₀) a) s hs) ▸ ha m₀ d₀ s d₂ hs
    · exact (Subtype.ext (by
          change Localization.mk _ s = 0
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) heq,
            Localization.mk_zero]) :
        Localization.mkTwistZero 𝒜 S
          (GradedRing.proj 𝒜 (m, d₁) (DirectSum.decompose 𝒜 a (m₀, d₀) : A))
          (Localization.proj_mem 𝒜 (m, d₁) _) s hs = 0) ▸ q.asHomogeneousIdeal.toIdeal.zero_mem

omit [IsOrderedCancelAddMonoid M] in
private lemma pure_mem_twistZeroComapIdeal_iff
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S))
    {m : M} {d : G} {a : A} {s : S}
    (ha : ∀ m' d', m' ≠ m → GradedRing.proj 𝒜 (m', d') a = 0)
    (hs : (s : A) ∈ 𝒜 (m, d)) :
    a ∈ twistZeroComapIdeal 𝒜 S hS_cofinal q ↔
      (⟨Localization.mk a s, ⟨m, d, a, s, ha, hs, rfl⟩⟩ : Localization.twistZeroSubring 𝒜 S) ∈
        q.asHomogeneousIdeal := by
  let z : Localization.twistZeroSubring 𝒜 S := ⟨Localization.mk a s, ⟨m, d, a, s, ha, hs, rfl⟩⟩
  change a ∈ twistZeroComapIdeal 𝒜 S hS_cofinal q ↔ z ∈ q.asHomogeneousIdeal
  refine ⟨fun hmem ↦ ?_, fun hzq m' d₁ s' d₂ hs' ↦ ?_⟩
  · classical
    rw [← DirectSum.sum_support_decompose (Localization.twistZeroGrading 𝒜 S) z]
    refine q.asHomogeneousIdeal.toIdeal.sum_mem fun g _ ↦ ?_
    have hcomp : (DirectSum.decompose (Localization.twistZeroGrading 𝒜 S) z g :
        Localization.twistZeroSubring 𝒜 S) =
        Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m, g + d) a)
          (Localization.proj_mem 𝒜 (m, g + d) a) s hs :=
      Subtype.ext (Localization.decompose_twistZeroGrading_apply 𝒜 S z ha hs rfl g)
    exact hcomp ▸ hmem m (g + d) s d hs
  · by_cases hm' : m' = m
    · subst hm'
      rw [← HomogeneousIdeal.mem_iff,
        mkTwistZero_mem_iff_of_same_twist 𝒜 S (Localization.proj_mem 𝒜 (m', d₁) a) hs' hs]
      have hcomp : Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m', d₁) a)
          (Localization.proj_mem 𝒜 (m', d₁) a) s hs =
          (DirectSum.decompose (Localization.twistZeroGrading 𝒜 S) z (d₁ - d) :
            Localization.twistZeroSubring 𝒜 S) := by
        apply Subtype.ext
        rw [Localization.decompose_twistZeroGrading_apply 𝒜 S z ha hs rfl (d₁ - d), sub_add_cancel]
        rfl
      exact hcomp ▸ q.asHomogeneousIdeal.isHomogeneous (d₁ - d) hzq
    · exact (Subtype.ext (by
          change Localization.mk (GradedRing.proj 𝒜 (m', d₁) a) s' = 0
          rw [ha m' d₁ hm', Localization.mk_zero]) :
        Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (m', d₁) a)
          (Localization.proj_mem 𝒜 (m', d₁) a) s' hs' = 0) ▸ q.asHomogeneousIdeal.toIdeal.zero_mem

/-- The twist-zero pullback ideal `twistZeroComapIdeal 𝒜 S hS_cofinal q` is prime whenever `M` is
linearly ordered cancellative and `S` is twist-cofinal. -/
theorem isPrime_twistZeroComapIdeal
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) :
    (twistZeroComapIdeal 𝒜 S hS_cofinal q).toIdeal.IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : A) ∈ twistZeroComapIdeal 𝒜 S hS_cofinal q := by
      rw [← HomogeneousIdeal.mem_iff, htop]; exact Submodule.mem_top
    have h1mem : (1 : A) ∈ 𝒜 (0, 0) := SetLike.one_mem_graded 𝒜
    have h1q : (1 : Localization.twistZeroSubring 𝒜 S) ∈ q.asHomogeneousIdeal.toIdeal := by
      have heq : Localization.mkTwistZero 𝒜 S (GradedRing.proj 𝒜 (0, 0) (1 : A))
          (Localization.proj_mem 𝒜 (0, 0) 1) 1 h1mem = 1 := by
        apply Subtype.ext; change Localization.mk _ 1 = 1
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 h1mem, Localization.mk_one]
      exact heq ▸ h1 0 0 1 0 h1mem
    exact q.isPrime.ne_top (q.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr h1q)
  · by_contra! hnot
    obtain ⟨hx_not, hy_not⟩ := hnot
    classical
    let P := twistZeroComapIdeal 𝒜 S hS_cofinal q
    have hnotmem : ∀ (u : A) (m : M) (d : G),
        m ∉ (DirectSum.decompose 𝒜 u).support.image Prod.fst →
        GradedRing.proj 𝒜 (m, d) u = 0 := fun u m d hm ↦ by
      rw [GradedRing.proj_apply]; by_contra hne
      exact hm (Finset.mem_image.mpr ⟨(m, d),
        DFinsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0]), rfl⟩)
    let Tx := (DirectSum.decompose 𝒜 x).support.image Prod.fst
    let Ty := (DirectSum.decompose 𝒜 y).support.image Prod.fst
    let Sx := Tx.filter fun m ↦ twistProj 𝒜 m x ∉ P
    let Sy := Ty.filter fun m ↦ twistProj 𝒜 m y ∉ P
    have hSx : Sx.Nonempty := by
      rw [Finset.filter_nonempty_iff]; by_contra hall; push Not at hall
      exact hx_not (sum_twistProj 𝒜 (hnotmem x) ▸ P.toIdeal.sum_mem hall)
    have hSy : Sy.Nonempty := by
      rw [Finset.filter_nonempty_iff]; by_contra hall; push Not at hall
      exact hy_not (sum_twistProj 𝒜 (hnotmem y) ▸ P.toIdeal.sum_mem hall)
    let m₁ := Sx.max' hSx
    let m₂ := Sy.max' hSy
    have hm₁ : m₁ ∈ Sx := Finset.max'_mem Sx hSx
    have hm₂ : m₂ ∈ Sy := Finset.max'_mem Sy hSy
    have hproj_xy : twistProj 𝒜 (m₁ + m₂) (x * y) ∈ P := by
      dsimp only [twistProj]
      exact P.toIdeal.sum_mem fun k _ ↦ P.isHomogeneous k hxy
    rw [twistProj_mul 𝒜 (hnotmem x) (hnotmem y)] at hproj_xy
    set A_diag := (Tx ×ˢ Ty).filter (fun ij ↦ ij.1 + ij.2 = m₁ + m₂)
    have hmem_diag : (m₁, m₂) ∈ A_diag := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hm₁).1, (Finset.mem_filter.mp hm₂).1⟩, rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem_diag] at hproj_xy
    have hrest : ∑ ij ∈ A_diag.erase (m₁, m₂), twistProj 𝒜 ij.1 x * twistProj 𝒜 ij.2 y ∈ P := by
      refine P.toIdeal.sum_mem fun ⟨i, j⟩ hij ↦ ?_
      have hne : (i, j) ≠ (m₁, m₂) := (Finset.mem_erase.mp hij).1
      have hfilt := Finset.mem_filter.mp (Finset.mem_erase.mp hij).2
      have hprod := Finset.mem_product.mp hfilt.1
      have hlt : m₁ < i ∨ m₂ < j := by
        by_contra! hle
        rcases eq_or_lt_of_le hle.1 with rfl | h1
        · exact hne (Prod.ext rfl (add_left_cancel hfilt.2))
        · exact (add_lt_add_of_lt_of_le h1 hle.2).ne hfilt.2
      rcases hlt with h1 | h2
      · exact P.toIdeal.mul_mem_right _ (by
          by_contra hni
          exact not_lt_of_ge (Finset.le_max' Sx i (Finset.mem_filter.mpr ⟨hprod.1, hni⟩)) h1)
      · exact P.toIdeal.mul_mem_left _ (by
          by_contra hnj
          exact not_lt_of_ge (Finset.le_max' Sy j (Finset.mem_filter.mpr ⟨hprod.2, hnj⟩)) h2)
    have htop_mul : twistProj 𝒜 m₁ x * twistProj 𝒜 m₂ y ∈ P := by
      simpa using P.toIdeal.sub_mem hproj_xy hrest
    obtain ⟨s₁, d₁, hs₁⟩ := hS_cofinal m₁
    obtain ⟨s₂, d₂, hs₂⟩ := hS_cofinal m₂
    let z₁ : Localization.twistZeroSubring 𝒜 S :=
      ⟨Localization.mk (twistProj 𝒜 m₁ x) s₁,
        ⟨m₁, d₁, twistProj 𝒜 m₁ x, s₁, twistProj_pure 𝒜 m₁ x, hs₁, rfl⟩⟩
    let z₂ : Localization.twistZeroSubring 𝒜 S :=
      ⟨Localization.mk (twistProj 𝒜 m₂ y) s₂,
        ⟨m₂, d₂, twistProj 𝒜 m₂ y, s₂, twistProj_pure 𝒜 m₂ y, hs₂, rfl⟩⟩
    have hz12 : z₁ * z₂ ∈ q.asHomogeneousIdeal.toIdeal := by
      have heq : z₁ * z₂ = ⟨Localization.mk (twistProj 𝒜 m₁ x * twistProj 𝒜 m₂ y) (s₁ * s₂),
          ⟨m₁ + m₂, d₁ + d₂, twistProj 𝒜 m₁ x * twistProj 𝒜 m₂ y, s₁ * s₂,
            Localization.pure_mul_pure 𝒜 (twistProj_pure 𝒜 m₁ x) (twistProj_pure 𝒜 m₂ y),
            SetLike.mul_mem_graded hs₁ hs₂, rfl⟩⟩ := Subtype.ext (Localization.mk_mul _ _ _ _)
      rw [heq]
      exact (pure_mem_twistZeroComapIdeal_iff 𝒜 S hS_cofinal q
        (Localization.pure_mul_pure 𝒜 (twistProj_pure 𝒜 m₁ x) (twistProj_pure 𝒜 m₂ y))
        (SetLike.mul_mem_graded hs₁ hs₂)).mp htop_mul
    rcases q.isPrime.mem_or_mem hz12 with h1 | h2
    · exact (Finset.mem_filter.mp hm₁).2
        ((pure_mem_twistZeroComapIdeal_iff 𝒜 S hS_cofinal q (twistProj_pure 𝒜 m₁ x) hs₁).mpr h1)
    · exact (Finset.mem_filter.mp hm₂).2
        ((pure_mem_twistZeroComapIdeal_iff 𝒜 S hS_cofinal q (twistProj_pure 𝒜 m₂ y) hs₂).mpr h2)

/-- Canonical continuous map `twistZeroComap : C(HomogeneousSpectrum (twistZeroGrading 𝒜 S),
HomogeneousSpectrum 𝒜)` for a twist-cofinal homogeneous submonoid `S` over an ordered cancellative
twist monoid `M`: a homogeneous element `a ∈ 𝒜 (m, d₁)` lies in `twistZeroComap q` if and only if
`a / s ∈ q` for some (equivalently any) `s ∈ S ∩ 𝒜 (m, d₂)`. -/
def twistZeroComap (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    C(HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S), HomogeneousSpectrum 𝒜) where
  toFun q := ⟨twistZeroComapIdeal 𝒜 S hS_cofinal q, isPrime_twistZeroComapIdeal 𝒜 S hS_cofinal q⟩
  continuous_toFun := by
    rw [(isTopologicalBasis_basicOpen_homogeneous 𝒜).continuous_iff]
    rintro _ ⟨f, ⟨⟨m, d₁⟩, hf⟩, rfl⟩
    obtain ⟨s, d₂, hs⟩ := hS_cofinal m
    have hpre : (fun q ↦ (⟨twistZeroComapIdeal 𝒜 S hS_cofinal q,
          isPrime_twistZeroComapIdeal 𝒜 S hS_cofinal q⟩ : HomogeneousSpectrum 𝒜)) ⁻¹'
        basicOpen 𝒜 f =
        basicOpen (Localization.twistZeroGrading 𝒜 S) (Localization.mkTwistZero 𝒜 S f hf s hs) := by
      ext q
      simp only [Set.mem_preimage, mem_basicOpen]
      exact not_congr
        (pure_mem_twistZeroComapIdeal_iff 𝒜 S hS_cofinal q (Localization.pure_of_mem 𝒜 hf) hs)
    exact hpre ▸ isOpen_basicOpen (Localization.twistZeroGrading 𝒜 S) _

/-- Definitional unfolding of the ideal underlying `twistZeroComap`. -/
theorem asHomogeneousIdeal_twistZeroComap
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) :
    (twistZeroComap 𝒜 S hS_cofinal q).asHomogeneousIdeal = twistZeroComapIdeal 𝒜 S hS_cofinal q :=
  rfl

/-- Membership of a homogeneous element `a ∈ 𝒜 (m, d₁)` in `twistZeroComap q` is equivalent to
`mkTwistZero a s ∈ q` for any `s ∈ S ∩ 𝒜 (m, d₂)`. -/
theorem mem_twistZeroComap_iff_of_mem
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S))
    {m : M} {d₁ d₂ : G} {a : A} (ha : a ∈ 𝒜 (m, d₁))
    {s : S} (hs : (s : A) ∈ 𝒜 (m, d₂)) :
    a ∈ (twistZeroComap 𝒜 S hS_cofinal q).asHomogeneousIdeal ↔
      Localization.mkTwistZero 𝒜 S a ha s hs ∈ q.asHomogeneousIdeal :=
  pure_mem_twistZeroComapIdeal_iff 𝒜 S hS_cofinal q (Localization.pure_of_mem 𝒜 ha) hs

private def twistZeroComapInvFun (p : HomogeneousSpectrum 𝒜)
    (hp : Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)) :
    HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S) where
  asHomogeneousIdeal :=
    ⟨(p.asHomogeneousIdeal.toIdeal.map (algebraMap A (Localization S))).comap
        (Localization.twistZeroSubring 𝒜 S).subtype,
      fun g z hz ↦ by
        obtain ⟨m, d, a, s, ha, hs, hzeq⟩ := (Localization.mem_twistZeroSubring_iff 𝒜 S z).mp z.2
        have hzmap : Localization.mk a s ∈
            p.asHomogeneousIdeal.toIdeal.map (algebraMap A (Localization S)) := hzeq ▸ hz
        rw [IsLocalization.mem_map_algebraMap_iff S (Localization S)] at hzmap
        rcases hzmap with ⟨⟨⟨b, hb⟩, t⟩, htab⟩
        change Localization.mk a s * Localization.mk (t : A) 1 = Localization.mk b 1 at htab
        rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists] at htab
        obtain ⟨c, hc⟩ := htab
        obtain ⟨⟨mc, dc⟩, hdc⟩ := hS.isHomogeneousElem c.2
        obtain ⟨⟨mt, dt⟩, hdt⟩ := hS.isHomogeneousElem t.2
        have hct_a : ((c : A) * (t : A)) * a ∈ p.asHomogeneousIdeal.toIdeal := by
          have heq : ((c : A) * (t : A)) * a = (c : A) * ((s : A) * b) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hc
          exact heq ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hb)
        have hct_mem : (c : A) * (t : A) ∈ 𝒜 (mc + mt, dc + dt) := by
          simpa only [Prod.mk_add_mk] using SetLike.mul_mem_graded hdc hdt
        have hproj_mem : ((c : A) * (t : A)) * GradedRing.proj 𝒜 (m, g + d) a ∈
            p.asHomogeneousIdeal.toIdeal := by
          have h := p.asHomogeneousIdeal.isHomogeneous (mc + mt + m, dc + dt + (g + d)) hct_a
          rw [← GradedRing.proj_apply, Localization.proj_pure_mul_left 𝒜 hct_mem ha (g + d)] at h
          exact h
        rw [Ideal.mem_comap, Subring.coe_subtype,
          Localization.decompose_twistZeroGrading_apply 𝒜 S z ha hs hzeq g,
          IsLocalization.mem_map_algebraMap_iff S (Localization S)]
        refine ⟨⟨⟨((c : A) * (t : A)) * GradedRing.proj 𝒜 (m, g + d) a, hproj_mem⟩, c * t * s⟩, ?_⟩
        change Localization.mk _ s * Localization.mk ((c * t * s : S) : A) 1 = Localization.mk _ 1
        rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_assoc, mul_comm, mul_left_comm]⟩⟩
  isPrime :=
    (IsLocalization.isPrime_of_isPrime_disjoint S (Localization S)
      p.asHomogeneousIdeal.toIdeal p.isPrime hp).comap _

private lemma twistZeroComap_disjoint
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) :
    Disjoint (S : Set A) ((twistZeroComap 𝒜 S hS_cofinal q).asHomogeneousIdeal : Set A) := by
  refine Set.disjoint_left.mpr fun s hs hsp ↦ ?_
  obtain ⟨⟨m, d⟩, hsd⟩ := hS.isHomogeneousElem hs
  have h1q := (mem_twistZeroComap_iff_of_mem 𝒜 S hS_cofinal q hsd (s := ⟨s, hs⟩) hsd).mp hsp
  have h1 : Localization.mkTwistZero 𝒜 S s hsd ⟨s, hs⟩ hsd = 1 := by
    apply Subtype.ext; change Localization.mk s ⟨s, hs⟩ = 1
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  exact q.isPrime.ne_top (q.asHomogeneousIdeal.toIdeal.eq_top_iff_one.mpr (h1 ▸ h1q))

/-- The range of `twistZeroComap` is the set of homogeneous primes disjoint from `S`. -/
theorem twistZeroComap_range
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    Set.range (twistZeroComap 𝒜 S hS_cofinal) =
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)} := by
  ext p
  refine ⟨by rintro ⟨q, rfl⟩; exact twistZeroComap_disjoint 𝒜 S hS_cofinal q, fun hp ↦ ?_⟩
  refine ⟨twistZeroComapInvFun 𝒜 S p hp, HomogeneousSpectrum.ext (HomogeneousIdeal.ext' ?_)⟩
  rintro ⟨m, d₁⟩ a ha
  obtain ⟨s, d₂, hs⟩ := hS_cofinal m
  rw [mem_twistZeroComap_iff_of_mem 𝒜 S hS_cofinal _ ha hs]
  change Localization.mk a s ∈ p.asHomogeneousIdeal.toIdeal.map (algebraMap A (Localization S)) ↔
    a ∈ p.asHomogeneousIdeal
  rw [IsLocalization.mem_map_algebraMap_iff S (Localization S)]
  refine ⟨?_, fun hap ↦ ⟨⟨⟨a, hap⟩, s⟩, by
    change Localization.mk a s * Localization.mk (s : A) 1 = Localization.mk a 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩⟩⟩
  rintro ⟨⟨⟨b, hb⟩, t⟩, htab⟩
  change Localization.mk a s * Localization.mk (t : A) 1 = Localization.mk b 1 at htab
  rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at htab
  obtain ⟨c, hc⟩ := htab
  have hcta : ((c * t : S) : A) * a ∈ p.asHomogeneousIdeal.toIdeal := by
    have heq : ((c * t : S) : A) * a = (c : A) * ((s : A) * b) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hc
    exact heq ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_left _
      (p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hb)
  exact (p.isPrime.mem_or_mem hcta).resolve_left (Set.disjoint_left.mp hp (c * t).2)

/-- `twistZeroComap` is injective when `S` is twist-cofinal. -/
theorem twistZeroComap_injective
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    Function.Injective (twistZeroComap 𝒜 S hS_cofinal) := by
  intro q₁ q₂ heq
  refine HomogeneousSpectrum.ext (HomogeneousIdeal.ext' fun g z hz ↦ ?_)
  obtain ⟨m, d, a, s, ha, hs, hzeq⟩ := (Localization.mem_twistZeroGrading_iff 𝒜 S g z).mp hz
  have hzmk : z = Localization.mkTwistZero 𝒜 S a ha s hs := Subtype.ext hzeq
  rw [hzmk, ← mem_twistZeroComap_iff_of_mem 𝒜 S hS_cofinal q₁ ha hs,
    ← mem_twistZeroComap_iff_of_mem 𝒜 S hS_cofinal q₂ ha hs, heq]

/-- `twistZeroComap` is a topological embedding when `S` is twist-cofinal. -/
theorem twistZeroComap_isEmbedding
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    IsEmbedding (twistZeroComap 𝒜 S hS_cofinal) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, twistZeroComap_injective 𝒜 S hS_cofinal⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ?_,
    fun ⟨V, hV, hVU⟩ ↦ hVU ▸ hV.preimage (twistZeroComap 𝒜 S hS_cofinal).continuous⟩
  let ℬ := Localization.twistZeroGrading 𝒜 S
  obtain ⟨ℱ, hℱsub, rfl⟩ := (isTopologicalBasis_basicOpen_homogeneous ℬ).open_iff_eq_sUnion.mp hU
  have hlift : ∀ B ∈ ℱ, ∃ a : A, twistZeroComap 𝒜 S hS_cofinal ⁻¹' basicOpen 𝒜 a = B := by
    intro B hB
    obtain ⟨z, ⟨g, hzg⟩, rfl⟩ := hℱsub hB
    obtain ⟨m, d, a, s, ha, hs, hzeq⟩ := (Localization.mem_twistZeroGrading_iff 𝒜 S g z).mp hzg
    refine ⟨a, ?_⟩
    ext q'
    simp only [Set.mem_preimage, mem_basicOpen, (Subtype.ext hzeq :
      z = Localization.mkTwistZero 𝒜 S a ha s hs)]
    exact not_congr (mem_twistZeroComap_iff_of_mem 𝒜 S hS_cofinal q' ha hs)
  choose a_of ha_of using hlift
  refine ⟨⋃ (B : Set (HomogeneousSpectrum ℬ)) (hB : B ∈ ℱ), basicOpen 𝒜 (a_of B hB),
    isOpen_iUnion fun B ↦ isOpen_iUnion fun hB ↦ isOpen_basicOpen 𝒜 (a_of B hB), ?_⟩
  rw [Set.preimage_iUnion₂]
  ext q
  simp only [Set.mem_iUnion, Set.mem_sUnion]
  exact ⟨fun ⟨B, hB, hqB⟩ ↦ ⟨B, hB, ha_of B hB ▸ hqB⟩,
    fun ⟨B, hB, hqB⟩ ↦ ⟨B, hB, (ha_of B hB).symm ▸ hqB⟩⟩

/-- **Twist-zero localization homeomorphism**: for a twist-cofinal homogeneous submonoid `S` over
an ordered cancellative twist monoid `M`, `HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)`
is homeomorphic to `{p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) p.asHomogeneousIdeal}`. -/
noncomputable def twistZeroHomeomorph
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S) ≃ₜ
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)} :=
  (twistZeroComap_isEmbedding 𝒜 S hS_cofinal).toHomeomorph.trans
    (Homeomorph.setCongr (twistZeroComap_range 𝒜 S hS_cofinal))

@[simp, grind =]
theorem coe_twistZeroHomeomorph_apply
    (hS_cofinal : ∀ m : M, ∃ (s : S) (d : G), (s : A) ∈ 𝒜 (m, d))
    (q : HomogeneousSpectrum (Localization.twistZeroGrading 𝒜 S)) :
    ((twistZeroHomeomorph 𝒜 S hS_cofinal q :
      {p : HomogeneousSpectrum 𝒜 | Disjoint (S : Set A) (p.asHomogeneousIdeal : Set A)}) :
      HomogeneousSpectrum 𝒜) = twistZeroComap 𝒜 S hS_cofinal q := rfl

end TwistZeroComap

/-- When `S = Submonoid.powers f` is twist-cofinal for a homogeneous element `f : A`,
`twistZeroComap` is an open embedding onto `basicOpen 𝒜 f`. -/
theorem twistZeroComap_away_isOpenEmbedding {M G σ A : Type*} [CommRing A]
    [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
    [AddCommGroup G] [DecidableEq G] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : M × G → σ) [GradedRing 𝒜] {f : A} (hf : SetLike.IsHomogeneousElem 𝒜 f)
    (hcofinal : ∀ m : M, ∃ (s : Submonoid.powers f) (d : G), (s : A) ∈ 𝒜 (m, d)) :
    let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
    IsOpenEmbedding (twistZeroComap 𝒜 (Submonoid.powers f) hcofinal) ∧
      Set.range (twistZeroComap 𝒜 (Submonoid.powers f) hcofinal) = basicOpen 𝒜 f := by
  dsimp only
  let _ : (Submonoid.powers f).IsHomogeneous 𝒜 := Submonoid.isHomogeneous_powers hf
  have hrange : Set.range (twistZeroComap 𝒜 (Submonoid.powers f) hcofinal) = basicOpen 𝒜 f := by
    rw [twistZeroComap_range]; ext p
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, SetLike.mem_coe, mem_basicOpen]
    exact ⟨fun h hfmem ↦ h (Submonoid.mem_powers f) hfmem, fun hfnot _ ⟨n, hn⟩ hfn ↦
      hfnot (p.isPrime.mem_of_pow_mem n (by simpa [← hn] using hfn))⟩
  exact ⟨⟨twistZeroComap_isEmbedding 𝒜 (Submonoid.powers f) hcofinal,
    hrange ▸ isOpen_basicOpen 𝒜 f⟩, hrange⟩

end HomogeneousSpectrum
