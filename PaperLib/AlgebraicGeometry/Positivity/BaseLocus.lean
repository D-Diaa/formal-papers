module

public import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
public import PaperLib.AlgebraicGeometry.Picard.Ample

/-!
# Base Loci, Noetherian Stabilization, and Augmented and Diminished Base Loci

For an invertible sheaf $\mathcal{L}$ on a scheme $X$, the base locus $\mathrm{Bs}(\mathcal{L})$ is
the complement of $\bigcup_{s \in \Gamma(X, \mathcal{L})} X_s$. Descending to `LineBundleClass X`
yields scheme-theoretic base loci, stable base loci $\mathbf{B}(a)$ and semiampleness with
Noetherian stabilization, polarization-independent rational stable/augmented/diminished base loci
$(\mathbf{B}_-, \mathbf{B}, \mathbf{B}_+)$ on $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$,
and strict three-tier separation witnesses on $\mathbb{P}^1_K$ ($\mathbb{P}^1_{\mathbb{Q}}$).

## Main declarations

- `InvertibleSheaf.baseLocus`, `InvertibleSheaf.baseLocus_eq_empty_iff`,
  `Scheme.CartierDivisor.baseLocus_toInvertibleSheaf`, `LineBundleClass.baseLocus`,
  `LineBundleClass.baseLocus_mul_subset`, `LineBundleClass.baseLocus_pullback_subset`.
- `LineBundleClass.stableBaseLocus`, `LineBundleClass.stableBaseLocus_pow_eq`,
  `LineBundleClass.IsSemiample`, `LineBundleClass.IsAmple.isSemiample`,
  `LineBundleClass.exists_pos_forall_pos_baseLocus_pow_mul_eq_stableBaseLocus`,
  `LineBundleClass.isSemiample_iff_stableBaseLocus_eq_empty`.
- `LineBundleClass.qStableBaseLocus`, `LineBundleClass.qStableBaseLocus_eq_of_nsmul_eq`,
  `LineBundleClass.augmentedBaseLocusWith`, `LineBundleClass.diminishedBaseLocusWith`,
  `LineBundleClass.augmentedBaseLocus`, `LineBundleClass.diminishedBaseLocus`,
  `LineBundleClass.augmentedBaseLocusWith_eq_of_isAmple`,
  `LineBundleClass.diminishedBaseLocusWith_eq_of_isAmple`.
- `projectiveLine.diminishedBaseLocus_twistingSheaf_one`, `projectiveLine.augmentedBaseLocus_zero`,
  `projectiveLine.diminishedBaseLocus_twistingSheaf_neg_one`,
  `projectiveLine.exists_isSemiample_projectiveLine_rat`,
  `projectiveLine.exists_not_isSemiample_projectiveLine_rat`.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Part 1: Base Loci on Invertible Sheaves, Cartier Divisors, and Line-Bundle Classes -/

namespace InvertibleSheaf

section BaseLocus

variable {X : Scheme.{u}}

/-- The **base locus** $\mathrm{Bs}(\mathcal{L})$ of an invertible sheaf $\mathcal{L}$ on $X$,
defined as the complement of $\bigcup_{s \in \Gamma(X, \mathcal{L})} X_s$. -/
def baseLocus (L : InvertibleSheaf X) : Set X :=
  ((⨆ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s : X.Opens) : Set X)ᶜ

/-- Definitional unfolding of `InvertibleSheaf.baseLocus`. -/
theorem baseLocus_def (L : InvertibleSheaf X) :
    L.baseLocus = ((⨆ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s : X.Opens) : Set X)ᶜ := by rfl

/-- A point lies in $\mathrm{Bs}(\mathcal{L})$ iff every global section of $\mathcal{L}$ vanishes
at it. -/
@[grind =]
theorem mem_baseLocus_iff {L : InvertibleSheaf X} {x : X} :
    x ∈ L.baseLocus ↔ ∀ s : Γ(L.obj, ⊤), x ∉ L.obj.nonvanishingLocus s := by
  rw [baseLocus_def, Set.mem_compl_iff, SetLike.mem_coe, Opens.mem_iSup, not_exists]

/-- A point lies outside $\mathrm{Bs}(\mathcal{L})$ if and only if some global section of
$\mathcal{L}$ does not vanish at $x$. -/
theorem notMem_baseLocus_iff {L : InvertibleSheaf X} {x : X} :
    x ∉ L.baseLocus ↔ ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s := by
  rw [mem_baseLocus_iff]; push Not; rfl

/-- The base locus $\mathrm{Bs}(\mathcal{L})$ is Zariski closed in $X$. -/
theorem isClosed_baseLocus (L : InvertibleSheaf X) : IsClosed L.baseLocus :=
  (⨆ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s : X.Opens).isOpen.isClosed_compl

/-- $\mathrm{Bs}(\mathcal{L}) = \emptyset$ if and only if $\mathcal{L}$ is globally generated. -/
@[simp]
theorem baseLocus_eq_empty_iff {L : InvertibleSheaf X} :
    L.baseLocus = ∅ ↔ L.IsGloballyGenerated := by
  rw [Set.eq_empty_iff_forall_notMem, isGloballyGenerated_iff]
  exact forall_congr' fun _ ↦ notMem_baseLocus_iff

/-- Isomorphic invertible sheaves on $X$ have identical base loci. -/
theorem baseLocus_eq_of_iso {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj) :
    L.baseLocus = K.baseLocus := by
  ext x; rw [← not_iff_not, notMem_baseLocus_iff, notMem_baseLocus_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨e.hom.app ⊤ s, (Scheme.Modules.nonvanishingLocus_hom_app e s).symm ▸ hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨e.symm.hom.app ⊤ t,
      (Scheme.Modules.nonvanishingLocus_hom_app e.symm t).symm ▸ ht⟩⟩

end BaseLocus

end InvertibleSheaf

namespace Scheme.CartierDivisor

section CartierComparison

variable {X : Scheme.{u}} [IsIntegral X]

/-- On an integral scheme $X$, the base locus of $\mathcal{O}_X(D)$ coincides with the complete
linear system base locus $\mathrm{Bs}\lvert D \rvert$. -/
@[simp]
theorem baseLocus_toInvertibleSheaf (D : CartierDivisor X) :
    D.toInvertibleSheaf.baseLocus = D.baseLocus := by
  let e : D.sheaf ≅ D.toInvertibleSheaf.obj := eqToIso (toInvertibleSheaf_obj D).symm
  rw [InvertibleSheaf.baseLocus_def, baseLocus_eq_compl_iSup_nonvanishingLocus]
  congr 1; apply congrArg SetLike.coe; apply le_antisymm
  · refine iSup_le fun t ↦ le_iSup_of_le (e.symm.hom.app ⊤ t) ?_
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
  · refine iSup_le fun s ↦ le_iSup_of_le (e.hom.app ⊤ s) ?_
    rw [Scheme.Modules.nonvanishingLocus_hom_app]

end CartierComparison

end Scheme.CartierDivisor

namespace LineBundleClass

section BaseLocus

variable {X Y : Scheme.{u}}

/-- The **base locus** $\mathrm{Bs}(a) \subseteq X$ of a line-bundle class $a \in \mathrm{Pic}(X)$,
descended from `InvertibleSheaf.baseLocus`. -/
noncomputable def baseLocus (a : LineBundleClass X) : Set X :=
  LineBundleClass.lift InvertibleSheaf.baseLocus
    (fun _ _ ⟨e⟩ ↦ InvertibleSheaf.baseLocus_eq_of_iso e) a

/-- Definitional unfolding of `LineBundleClass.baseLocus`. -/
theorem baseLocus_def (a : LineBundleClass X) :
    a.baseLocus = LineBundleClass.lift InvertibleSheaf.baseLocus
      (fun _ _ ⟨e⟩ ↦ InvertibleSheaf.baseLocus_eq_of_iso e) a := by rfl

/-- For any invertible sheaf $\mathcal{L}$ on $X$,
$\mathrm{Bs}([\mathcal{L}]) = \mathrm{Bs}(\mathcal{L})$. -/
@[simp, grind =]
theorem baseLocus_mk (L : InvertibleSheaf X) : (mk L).baseLocus = L.baseLocus := lift_mk L

/-- The base locus $\mathrm{Bs}(a)$ of any line-bundle class is Zariski closed in $X$. -/
theorem isClosed_baseLocus (a : LineBundleClass X) : IsClosed a.baseLocus := by
  obtain ⟨L, rfl⟩ := mk_surjective a; rw [baseLocus_mk]; exact L.isClosed_baseLocus

/-- On an integral scheme $X$, $\mathrm{Bs}([\mathcal{O}_X(D)]) = \mathrm{Bs}\lvert D \rvert$. -/
@[simp]
theorem baseLocus_toLineBundleClass [IsIntegral X] (D : Scheme.CartierDivisor X) :
    D.toLineBundleClass.baseLocus = D.baseLocus := by
  have hmk : D.toLineBundleClass = mk D.toInvertibleSheaf :=
    Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
      ⟨(eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj D)).symm⟩
  rw [hmk, baseLocus_mk, Scheme.CartierDivisor.baseLocus_toInvertibleSheaf]

/-- The trivial line-bundle class $1 = [\mathcal{O}_X]$ has empty base locus. -/
@[simp]
theorem baseLocus_one : (1 : LineBundleClass X).baseLocus = ∅ := by
  rw [← mk_trivial, baseLocus_mk, InvertibleSheaf.baseLocus_eq_empty_iff,
    InvertibleSheaf.isGloballyGenerated_iff]
  obtain ⟨s, hs⟩ := (mk_eq_one_iff_exists_nonvanishingLocus_eq_top
    (L := InvertibleSheaf.trivial X)).mp mk_trivial
  exact fun x ↦ ⟨s, hs.symm ▸ Opens.mem_top x⟩

/-- $\mathrm{Bs}(a) = \emptyset$ iff every representing invertible sheaf is globally generated. -/
theorem baseLocus_eq_empty_iff_forall_isGloballyGenerated {a : LineBundleClass X} :
    a.baseLocus = ∅ ↔ ∀ L : InvertibleSheaf X, mk L = a → L.IsGloballyGenerated := by
  obtain ⟨L₀, rfl⟩ := mk_surjective a
  rw [baseLocus_mk, InvertibleSheaf.baseLocus_eq_empty_iff]
  refine ⟨fun h L hL ↦ ?_, fun h ↦ h L₀ rfl⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hL
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e.symm).mp h

/-- Subadditivity of base loci: $\mathrm{Bs}(a \cdot b) \subseteq \mathrm{Bs}(a) \cup
\mathrm{Bs}(b)$. -/
theorem baseLocus_mul_subset (a b : LineBundleClass X) :
    (a * b).baseLocus ⊆ a.baseLocus ∪ b.baseLocus := by
  obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
  rw [← mk_tensorProduct, baseLocus_mk, baseLocus_mk, baseLocus_mk]
  intro x hx; by_contra hnot
  rw [Set.mem_union, not_or, InvertibleSheaf.notMem_baseLocus_iff,
    InvertibleSheaf.notMem_baseLocus_iff] at hnot
  obtain ⟨⟨s, hxs⟩, ⟨t, hxt⟩⟩ := hnot
  apply InvertibleSheaf.mem_baseLocus_iff.mp hx (InvertibleSheaf.tmulSection L K ⊤ s t)
  rw [InvertibleSheaf.nonvanishingLocus_tmulSection]; exact ⟨hxs, hxt⟩

/-- Power monotonicity: $\mathrm{Bs}(a^m) \subseteq \mathrm{Bs}(a)$ for every $m > 0$. -/
theorem baseLocus_pow_subset (a : LineBundleClass X) {m : ℕ} (hm : 0 < m) :
    (a ^ m).baseLocus ⊆ a.baseLocus := by
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [pow_one]
    · rw [pow_succ]
      exact (baseLocus_mul_subset (a ^ k) a).trans (Set.union_subset (ih hk) Set.Subset.rfl)

/-- Functoriality under scheme morphisms: $\mathrm{Bs}(f^* a) \subseteq f^{-1}(\mathrm{Bs}(a))$. -/
theorem baseLocus_pullback_subset (f : Y ⟶ X) (a : LineBundleClass X) :
    (pullback f a).baseLocus ⊆ f ⁻¹' a.baseLocus := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, baseLocus_mk, baseLocus_mk]
  intro y hy; by_contra hfy
  change f.base y ∉ L.baseLocus at hfy
  obtain ⟨s, hfs⟩ := InvertibleSheaf.notMem_baseLocus_iff.mp hfy
  let L' : InvertibleSheaf Y := (InvertibleSheaf.pullback f).obj L
  let s' : Γ(L'.obj, ⊤) := f.pullbackSections L.obj ⊤ s
  apply InvertibleSheaf.mem_baseLocus_iff.mp hy s'
  have hs' : L'.obj.nonvanishingLocus s' = f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections f L ⊤ s
  rw [hs']; exact hfs

end BaseLocus

/-! ### Part 2: Stable Base Locus, Semiampleness, and Noetherian Stabilization -/

section StableBaseLocus

variable {X Y : Scheme.{u}}

/-- The **stable base locus** $\mathbf{B}(a) = \bigcap_{m \ge 1} \mathrm{Bs}(a^m)$ of a
line-bundle class $a \in \mathrm{Pic}(X)$. -/
noncomputable def stableBaseLocus (a : LineBundleClass X) : Set X :=
  ⋂ (m : ℕ) (_ : 0 < m), (a ^ m).baseLocus

/-- Definitional unfolding of `LineBundleClass.stableBaseLocus`. -/
theorem stableBaseLocus_def (a : LineBundleClass X) :
    a.stableBaseLocus = ⋂ (m : ℕ) (_ : 0 < m), (a ^ m).baseLocus := by rfl

/-- A point lies in $\mathbf{B}(a)$ iff it lies in $\mathrm{Bs}(a^m)$ for all $m > 0$. -/
@[grind =]
theorem mem_stableBaseLocus_iff {a : LineBundleClass X} {x : X} :
    x ∈ a.stableBaseLocus ↔ ∀ m : ℕ, 0 < m → x ∈ (a ^ m).baseLocus := Set.mem_iInter₂

/-- The stable base locus $\mathbf{B}(a)$ is Zariski closed in $X$. -/
theorem isClosed_stableBaseLocus (a : LineBundleClass X) : IsClosed a.stableBaseLocus :=
  isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_baseLocus (a ^ m)

/-- For every $m > 0$, $\mathbf{B}(a) \subseteq \mathrm{Bs}(a^m)$. -/
theorem stableBaseLocus_subset_baseLocus_pow (a : LineBundleClass X) {m : ℕ} (hm : 0 < m) :
    a.stableBaseLocus ⊆ (a ^ m).baseLocus :=
  fun _ hx ↦ mem_stableBaseLocus_iff.mp hx m hm

/-- The stable base locus satisfies $\mathbf{B}(a) \subseteq \mathrm{Bs}(a)$. -/
theorem stableBaseLocus_subset_baseLocus (a : LineBundleClass X) :
    a.stableBaseLocus ⊆ a.baseLocus := by
  simpa only [pow_one] using stableBaseLocus_subset_baseLocus_pow a Nat.one_pos

/-- The trivial class $1 = [\mathcal{O}_X]$ has empty stable base locus. -/
@[simp]
theorem stableBaseLocus_one : (1 : LineBundleClass X).stableBaseLocus = ∅ :=
  Set.subset_empty_iff.mp ((stableBaseLocus_subset_baseLocus 1).trans baseLocus_one.subset)

/-- Subadditivity of stable base loci: $\mathbf{B}(a \cdot b) \subseteq \mathbf{B}(a) \cup
\mathbf{B}(b)$. -/
theorem stableBaseLocus_mul_subset (a b : LineBundleClass X) :
    (a * b).stableBaseLocus ⊆ a.stableBaseLocus ∪ b.stableBaseLocus := by
  intro x hx; by_contra hnot
  rw [Set.mem_union, not_or, mem_stableBaseLocus_iff, mem_stableBaseLocus_iff] at hnot
  push Not at hnot
  obtain ⟨⟨m₁, hm₁, hx₁⟩, ⟨m₂, hm₂, hx₂⟩⟩ := hnot
  have hmem := mem_stableBaseLocus_iff.mp hx (m₁ * m₂) (Nat.mul_pos hm₁ hm₂)
  rw [mul_pow] at hmem
  rcases baseLocus_mul_subset (a ^ (m₁ * m₂)) (b ^ (m₁ * m₂)) hmem with hxa | hxb
  · rw [pow_mul] at hxa; exact hx₁ (baseLocus_pow_subset (a ^ m₁) hm₂ hxa)
  · rw [mul_comm, pow_mul] at hxb; exact hx₂ (baseLocus_pow_subset (b ^ m₂) hm₁ hxb)

/-- Positive power invariance: $\mathbf{B}(a^k) = \mathbf{B}(a)$ for all $k > 0$. -/
@[simp]
theorem stableBaseLocus_pow_eq (a : LineBundleClass X) {k : ℕ} (hk : 0 < k) :
    (a ^ k).stableBaseLocus = a.stableBaseLocus := by
  apply Set.Subset.antisymm
  · intro x hx; refine mem_stableBaseLocus_iff.mpr fun m hm ↦ ?_
    have hmem := mem_stableBaseLocus_iff.mp hx m hm
    rw [← pow_mul, mul_comm, pow_mul] at hmem
    exact baseLocus_pow_subset (a ^ m) hk hmem
  · intro x hx; refine mem_stableBaseLocus_iff.mpr fun m hm ↦ ?_
    rw [← pow_mul]; exact mem_stableBaseLocus_iff.mp hx (k * m) (Nat.mul_pos hk hm)

/-- Pullback functoriality: $\mathbf{B}(f^* a) \subseteq f^{-1}(\mathbf{B}(a))$. -/
theorem stableBaseLocus_pullback_subset (f : Y ⟶ X) (a : LineBundleClass X) :
    (pullback f a).stableBaseLocus ⊆ f ⁻¹' a.stableBaseLocus := by
  intro y hy; refine mem_stableBaseLocus_iff.mpr fun m hm ↦ ?_
  have hpow : pullback f (a ^ m) = (pullback f a) ^ m := by
    rw [← pullbackHom_apply, map_pow, pullbackHom_apply]
  exact baseLocus_pullback_subset f (a ^ m) (hpow ▸ mem_stableBaseLocus_iff.mp hy m hm)

/-- A line-bundle class $a \in \mathrm{Pic}(X)$ is **semiample** if $\mathrm{Bs}(a^m) = \emptyset$
for some integer $m \ge 1$. -/
def IsSemiample (a : LineBundleClass X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (a ^ m).baseLocus = ∅

/-- Definitional unfolding of `LineBundleClass.IsSemiample`. -/
theorem isSemiample_def (a : LineBundleClass X) :
    a.IsSemiample = (∃ m : ℕ, 0 < m ∧ (a ^ m).baseLocus = ∅) := by rfl

/-- A line-bundle class $a$ is semiample iff $\mathrm{Bs}(a^m) = \emptyset$ for some $m > 0$. -/
@[grind =]
theorem isSemiample_iff {a : LineBundleClass X} :
    a.IsSemiample ↔ ∃ m : ℕ, 0 < m ∧ (a ^ m).baseLocus = ∅ := Iff.rfl

/-- Semiampleness is equivalent to global generation of some positive power $a^m$. -/
theorem isSemiample_iff_exists_isGloballyGenerated {a : LineBundleClass X} :
    a.IsSemiample ↔ ∃ m : ℕ, 0 < m ∧
      ∀ L : InvertibleSheaf X, mk L = a ^ m → L.IsGloballyGenerated := by
  simp_rw [isSemiample_iff, baseLocus_eq_empty_iff_forall_isGloballyGenerated]

/-- The trivial line-bundle class $1 = [\mathcal{O}_X]$ is semiample. -/
theorem IsSemiample.one : (1 : LineBundleClass X).IsSemiample :=
  ⟨1, Nat.one_pos, by rw [one_pow, baseLocus_one]⟩

/-- Every semiample line-bundle class has empty stable base locus. -/
theorem IsSemiample.stableBaseLocus_eq_empty {a : LineBundleClass X} (ha : a.IsSemiample) :
    a.stableBaseLocus = ∅ := by
  obtain ⟨m, hm, h0⟩ := ha
  exact Set.subset_empty_iff.mp ((stableBaseLocus_subset_baseLocus_pow a hm).trans h0.subset)

/-- Semiampleness is closed under multiplication in $\mathrm{Pic}(X)$. -/
theorem IsSemiample.mul {a b : LineBundleClass X} (ha : a.IsSemiample) (hb : b.IsSemiample) :
    (a * b).IsSemiample := by
  obtain ⟨m₁, hm₁, h₁⟩ := ha; obtain ⟨m₂, hm₂, h₂⟩ := hb
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, Set.subset_empty_iff.mp ?_⟩
  rw [mul_pow]; refine (baseLocus_mul_subset _ _).trans (Set.union_subset ?_ ?_)
  · rw [pow_mul]; exact (baseLocus_pow_subset (a ^ m₁) hm₂).trans h₁.subset
  · rw [mul_comm, pow_mul]; exact (baseLocus_pow_subset (b ^ m₂) hm₁).trans h₂.subset

/-- Semiampleness is preserved under all natural powers $a^n$ ($n \in \mathbb{N}$). -/
theorem IsSemiample.pow {a : LineBundleClass X} (ha : a.IsSemiample) (n : ℕ) :
    (a ^ n).IsSemiample := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero]; exact IsSemiample.one
  · obtain ⟨m, hm, h0⟩ := ha
    refine ⟨m, hm, ?_⟩; rw [← pow_mul, mul_comm, pow_mul]
    exact Set.subset_empty_iff.mp ((baseLocus_pow_subset (a ^ m) hn).trans h0.subset)

/-- Semiampleness is preserved under contravariant pullback along scheme morphisms. -/
theorem IsSemiample.pullback (f : Y ⟶ X) {a : LineBundleClass X} (ha : a.IsSemiample) :
    (LineBundleClass.pullback f a).IsSemiample := by
  obtain ⟨m, hm, h0⟩ := ha
  refine ⟨m, hm, Set.subset_empty_iff.mp ?_⟩
  have hpow : (LineBundleClass.pullback f a) ^ m = LineBundleClass.pullback f (a ^ m) := by
    rw [← pullbackHom_apply, ← map_pow, pullbackHom_apply]
  rw [hpow]
  exact (baseLocus_pullback_subset f (a ^ m)).trans (by rw [h0]; exact Set.preimage_empty.subset)

/-- Every ample line-bundle class on any scheme $X$ is semiample. -/
theorem IsAmple.isSemiample {a : LineBundleClass X} (ha : a.IsAmple) : a.IsSemiample := by
  obtain ⟨N, hN, hgen⟩ := ha.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  exact isSemiample_iff_exists_isGloballyGenerated.mpr
    ⟨N, hN, fun L hL ↦ (hgen N le_rfl L (by rw [mk_trivial, mul_one, hL])).1⟩

/-- Every ample line-bundle class on any scheme $X$ has empty stable base locus. -/
theorem IsAmple.stableBaseLocus_eq_empty {a : LineBundleClass X} (ha : a.IsAmple) :
    a.stableBaseLocus = ∅ :=
  ha.isSemiample.stableBaseLocus_eq_empty

/-- **Noetherian stabilization of the stable base locus.** When $X$ is a Noetherian topological
space, there exists $m_0 \ge 1$ such that $\mathrm{Bs}(a^{d m_0}) = \mathbf{B}(a)$ for all
$d \ge 1$. -/
theorem exists_pos_forall_pos_baseLocus_pow_mul_eq_stableBaseLocus [NoetherianSpace X]
    (a : LineBundleClass X) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ d : ℕ, 0 < d → (a ^ (d * m₀)).baseLocus = a.stableBaseLocus := by
  classical
  let S : Set X := a.stableBaseLocusᶜ
  have hcov : S ⊆ ⋃ i : {m : ℕ // 0 < m}, ((a ^ i.1).baseLocus)ᶜ := fun x hx ↦ by
    simp only [S, stableBaseLocus_def, Set.compl_iInter, Set.mem_iUnion] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx; exact ⟨⟨m, hm⟩, hxm⟩
  obtain ⟨F₀, hF₀⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover
    (fun i : {m : ℕ // 0 < m} ↦ ((a ^ i.1).baseLocus)ᶜ)
    (fun i ↦ (isClosed_baseLocus (a ^ i.1)).isOpen_compl) hcov
  let F : Finset ℕ := insert 1 (F₀.image Subtype.val)
  have hF_pos : ∀ m ∈ F, 0 < m := fun m hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Nat.one_pos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm'; exact i.2
  have hstab_F : a.stableBaseLocus = ⋂ m ∈ F, (a ^ m).baseLocus := by
    refine Set.Subset.antisymm
      (Set.subset_iInter₂ fun m hm ↦ stableBaseLocus_subset_baseLocus_pow a (hF_pos m hm))
      fun x hx ↦ ?_
    by_contra hnot
    obtain ⟨i, hiF₀, hxi⟩ := Set.mem_iUnion₂.mp (hF₀ hnot)
    exact hxi (Set.mem_iInter₂.mp hx i.1
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hiF₀)))
  let m₀ : ℕ := ∏ m ∈ F, m
  have hm₀ : 0 < m₀ := Finset.prod_pos hF_pos
  refine ⟨m₀, hm₀, fun d hd ↦ Set.Subset.antisymm ?_
    (stableBaseLocus_subset_baseLocus_pow a (Nat.mul_pos hd hm₀))⟩
  rw [hstab_F]; refine Set.subset_iInter₂ fun m hm ↦ ?_
  obtain ⟨k, hk⟩ := dvd_trans (Finset.dvd_prod_of_mem (fun n ↦ n) hm) (dvd_mul_left m₀ d)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
    (Nat.mul_pos hd hm₀).ne' (by rw [hk0, mul_zero] at hk; exact hk)
  rw [hk, pow_mul]; exact baseLocus_pow_subset (a ^ m) hk_pos

/-- On a Noetherian topological space $X$, $a$ is semiample iff $\mathbf{B}(a) = \emptyset$. -/
theorem isSemiample_iff_stableBaseLocus_eq_empty [NoetherianSpace X] {a : LineBundleClass X} :
    a.IsSemiample ↔ a.stableBaseLocus = ∅ := by
  refine ⟨IsSemiample.stableBaseLocus_eq_empty, fun h ↦ ?_⟩
  obtain ⟨m₀, hm₀, hstab⟩ := exists_pos_forall_pos_baseLocus_pow_mul_eq_stableBaseLocus a
  exact ⟨m₀, hm₀, by simpa only [one_mul, h] using hstab 1 Nat.one_pos⟩

end StableBaseLocus

/-! ### Part 3: Rational Stable, Augmented, and Diminished Base Loci -/

section AsymptoticBaseLoci

variable {X : Scheme.{u}}

private lemma exists_pos_nsmul_eq_zero_of_tmul_one_eq_zero {G : Type*} [AddCommGroup G] {g : G}
    (h : (1 : ℚ) ⊗ₜ[ℤ] g = 0) : ∃ k : ℕ, 0 < k ∧ k • g = 0 := by
  let : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ
      (TensorProduct.mk ℤ ℚ G 1)).mpr (TensorProduct.isBaseChange ℤ G ℚ)
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ G 1)).mp h
  refine ⟨s.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs), ?_⟩
  rcases Int.natAbs_eq s with hpos | hneg
  · exact natCast_zsmul g s.natAbs ▸ (hpos ▸ hs0 : (s.natAbs : ℤ) • g = 0)
  · have h2 : (-(s.natAbs : ℤ)) • g = 0 := hneg ▸ hs0
    rw [neg_zsmul, neg_eq_zero] at h2
    exact natCast_zsmul g s.natAbs ▸ h2

/-- **Denominator clearing in $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$.** Every
$\xi \in \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ admits $m \ge 1$ and $a \in
\mathrm{Pic}(X)$ with $m \xi = 1 \otimes a$. -/
theorem exists_pos_nsmul_eq_tmul_one (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ (m : ℕ) (_ : 0 < m) (a : LineBundleClass X),
      m • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a := by
  induction ξ using TensorProduct.inductionOn with
  | tmul q g =>
    refine ⟨q.den, q.pos, (Additive.toMul g) ^ q.num, ?_⟩
    have hq : (q.den : ℚ) * q = q.num • (1 : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num, zsmul_one]
    rw [TensorProduct.smul_tmul', nsmul_eq_mul, hq, TensorProduct.smul_tmul, ofMul_zpow,
      ofMul_toMul]
  | add x y ihx ihy =>
    obtain ⟨mx, hmx, ax, hx⟩ := ihx; obtain ⟨my, hmy, ay, hy⟩ := ihy
    refine ⟨mx * my, Nat.mul_pos hmx hmy, ax ^ my * ay ^ mx, ?_⟩
    have h1 : (mx * my) • x = my • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul ax) := by
      rw [mul_comm mx my, mul_smul, hx]
    have h2 : (mx * my) • y = mx • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul ay) := by rw [mul_smul, hy]
    rw [smul_add, h1, h2, ofMul_mul, ofMul_pow, ofMul_pow, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

/-- Any two positive integer denominator-clearing presentations $m_1 \xi = 1 \otimes a_1$ and
$m_2 \xi = 1 \otimes a_2$ satisfy $\mathbf{B}(a_1) = \mathbf{B}(a_2)$. -/
theorem stableBaseLocus_eq_of_nsmul_eq {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {a₁ a₂ : LineBundleClass X}
    (h₁ : m₁ • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a₁)
    (h₂ : m₂ • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a₂) :
    a₁.stableBaseLocus = a₂.stableBaseLocus := by
  have hdiff : (1 : ℚ) ⊗ₜ[ℤ] (m₂ • Additive.ofMul a₁ - m₁ • Additive.ofMul a₂) = 0 := by
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← h₁, ← h₂, ← mul_smul, ← mul_smul, mul_comm m₂ m₁, sub_self]
  obtain ⟨k, hk, hkill⟩ := exists_pos_nsmul_eq_zero_of_tmul_one_eq_zero hdiff
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← mul_smul, ← ofMul_pow, ← ofMul_pow] at hkill
  rw [← stableBaseLocus_pow_eq a₁ (Nat.mul_pos hk hm₂), Additive.ofMul.injective hkill,
    stableBaseLocus_pow_eq a₂ (Nat.mul_pos hk hm₁)]

/-- The **rational stable base locus** $\mathbf{B}(\xi) \subseteq X$ of
$\xi \in \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$. -/
noncomputable def qStableBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋂ (m : ℕ) (_ : 0 < m) (a : LineBundleClass X) (_ : m • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a),
    a.stableBaseLocus

/-- Definitional unfolding of `LineBundleClass.qStableBaseLocus`. -/
theorem qStableBaseLocus_def (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus ξ =
      ⋂ (m : ℕ) (_ : 0 < m) (a : LineBundleClass X) (_ : m • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a),
        a.stableBaseLocus := by rfl

/-- **Well-definedness of `qStableBaseLocus`**: if $m \xi = 1 \otimes a$ ($m > 0$), then
$\mathbf{B}(\xi) = \mathbf{B}(a)$. -/
theorem qStableBaseLocus_eq_of_nsmul_eq {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {m : ℕ} (hm : 0 < m) {a : LineBundleClass X}
    (h : m • ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) :
    qStableBaseLocus ξ = a.stableBaseLocus := by
  refine Set.Subset.antisymm (fun x hx ↦ (((Set.mem_iInter.mp hx m |> Set.mem_iInter.mp) hm
    |> Set.mem_iInter.mp) a |> Set.mem_iInter.mp) h) ?_
  refine Set.subset_iInter₂ fun m' hm' ↦ Set.subset_iInter₂ fun a' ha' ↦ ?_
  rw [stableBaseLocus_eq_of_nsmul_eq hm hm' h ha']

/-- On pure integral classes $1 \otimes a$, `qStableBaseLocus` recovers `stableBaseLocus`. -/
@[simp]
theorem qStableBaseLocus_tmul_one (a : LineBundleClass X) :
    qStableBaseLocus ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) = a.stableBaseLocus :=
  qStableBaseLocus_eq_of_nsmul_eq Nat.one_pos (one_smul ℕ _)

/-- The zero rational Picard class has empty rational stable base locus. -/
@[simp]
theorem qStableBaseLocus_zero :
    qStableBaseLocus (0 : ℚ ⊗[ℤ] Additive (LineBundleClass X)) = ∅ := by
  have h0 : (0 : ℚ ⊗[ℤ] Additive (LineBundleClass X)) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (1 : LineBundleClass X) := by simp
  rw [h0, qStableBaseLocus_tmul_one, stableBaseLocus_one]

/-- The rational stable base locus $\mathbf{B}(\xi)$ is Zariski closed in $X$. -/
theorem isClosed_qStableBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsClosed (qStableBaseLocus ξ) := by
  obtain ⟨m, hm, a, h⟩ := exists_pos_nsmul_eq_tmul_one ξ
  rw [qStableBaseLocus_eq_of_nsmul_eq hm h]; exact isClosed_stableBaseLocus a

/-- Positive rational scaling invariance: $\mathbf{B}(q \xi) = \mathbf{B}(\xi)$ for $q > 0$. -/
theorem qStableBaseLocus_smul_of_pos {q : ℚ} (hq : 0 < q)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus (q • ξ) = qStableBaseLocus ξ := by
  obtain ⟨m, hm, a, h⟩ := exists_pos_nsmul_eq_tmul_one ξ
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  lift q.num to ℕ using hnum_pos.le with p hp
  have hp_pos : 0 < p := Int.natCast_pos.mp hnum_pos
  have hq_clear : (m * q.den) • (q • ξ) = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ p) := by
    have hqd : q.den • (q • ξ) = p • ξ := by
      have hmul : (q.den : ℚ) * q = (p : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num, ← hp, Int.cast_natCast]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hmul, Nat.cast_smul_eq_nsmul]
    rw [mul_smul, hqd, smul_comm m p ξ, h, ← TensorProduct.tmul_smul, ← ofMul_pow]
  rw [qStableBaseLocus_eq_of_nsmul_eq (Nat.mul_pos hm q.pos) hq_clear,
    qStableBaseLocus_eq_of_nsmul_eq hm h, stableBaseLocus_pow_eq a hp_pos]

/-- Subadditivity of rational stable base loci: $\mathbf{B}(\xi + \eta) \subseteq \mathbf{B}(\xi)
\cup \mathbf{B}(\eta)$. -/
theorem qStableBaseLocus_add_subset (ξ η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus (ξ + η) ⊆ qStableBaseLocus ξ ∪ qStableBaseLocus η := by
  obtain ⟨m₁, hm₁, a, ha⟩ := exists_pos_nsmul_eq_tmul_one ξ
  obtain ⟨m₂, hm₂, b, hb⟩ := exists_pos_nsmul_eq_tmul_one η
  have hab : (m₁ * m₂) • (ξ + η) = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m₂ * b ^ m₁) := by
    have h1 : (m₁ * m₂) • ξ = m₂ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) := by
      rw [mul_comm m₁ m₂, mul_smul, ha]
    have h2 : (m₁ * m₂) • η = m₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b) := by rw [mul_smul, hb]
    rw [smul_add, h1, h2, ofMul_mul, ofMul_pow, ofMul_pow, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  rw [qStableBaseLocus_eq_of_nsmul_eq (Nat.mul_pos hm₁ hm₂) hab,
    qStableBaseLocus_eq_of_nsmul_eq hm₁ ha, qStableBaseLocus_eq_of_nsmul_eq hm₂ hb]
  refine (stableBaseLocus_mul_subset (a ^ m₂) (b ^ m₁)).trans ?_
  rw [stableBaseLocus_pow_eq a hm₂, stableBaseLocus_pow_eq b hm₁]

/-- Every semiample class $A \in \mathrm{Pic}(X)$ has $\mathbf{B}(1 \otimes A) = \emptyset$. -/
theorem IsSemiample.qStableBaseLocus_tmul_eq_empty {A : LineBundleClass X} (hA : A.IsSemiample) :
    qStableBaseLocus ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) = ∅ := by
  rw [qStableBaseLocus_tmul_one, hA.stableBaseLocus_eq_empty]

/-- The **$A$-polarized augmented base locus** $\mathbf{B}_{+,A}(\xi) =
\bigcap_{\varepsilon \in \mathbb{Q}_{>0}} \mathbf{B}(\xi - \varepsilon (1 \otimes A))$. -/
noncomputable def augmentedBaseLocusWith (A : LineBundleClass X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋂ (ε : ℚ) (_ : 0 < ε), qStableBaseLocus (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A))

/-- Definitional unfolding of `LineBundleClass.augmentedBaseLocusWith`. -/
theorem augmentedBaseLocusWith_def (A : LineBundleClass X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocusWith A ξ =
      ⋂ (ε : ℚ) (_ : 0 < ε), qStableBaseLocus (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by rfl

/-- A point lies in $\mathbf{B}_{+,A}(\xi)$ iff it lies in
$\mathbf{B}(\xi - \varepsilon (1 \otimes A))$ for all rational $\varepsilon > 0$. -/
@[grind =]
theorem mem_augmentedBaseLocusWith_iff {A : LineBundleClass X}
    {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {x : X} :
    x ∈ augmentedBaseLocusWith A ξ ↔
      ∀ ε : ℚ, 0 < ε → x ∈ qStableBaseLocus (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) :=
  Set.mem_iInter₂

/-- The **$A$-polarized diminished base locus** $\mathbf{B}_{-,A}(\xi) =
\bigcup_{\varepsilon \in \mathbb{Q}_{>0}} \mathbf{B}(\xi + \varepsilon (1 \otimes A))$. -/
noncomputable def diminishedBaseLocusWith (A : LineBundleClass X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋃ (ε : ℚ) (_ : 0 < ε), qStableBaseLocus (ξ + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A))

/-- Definitional unfolding of `LineBundleClass.diminishedBaseLocusWith`. -/
theorem diminishedBaseLocusWith_def (A : LineBundleClass X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocusWith A ξ =
      ⋃ (ε : ℚ) (_ : 0 < ε), qStableBaseLocus (ξ + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by rfl

/-- A point lies in $\mathbf{B}_{-,A}(\xi)$ iff it lies in
$\mathbf{B}(\xi + \varepsilon (1 \otimes A))$ for some rational $\varepsilon > 0$. -/
@[grind =]
theorem mem_diminishedBaseLocusWith_iff {A : LineBundleClass X}
    {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {x : X} :
    x ∈ diminishedBaseLocusWith A ξ ↔
      ∃ ε : ℚ, 0 < ε ∧ x ∈ qStableBaseLocus (ξ + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by
  simp only [diminishedBaseLocusWith_def, Set.mem_iUnion, exists_prop]

/-- The intrinsic **augmented base locus** $\mathbf{B}_+(\xi) = \bigcap_{A \text{ ample}}
\mathbf{B}_{+,A}(\xi)$. -/
noncomputable def augmentedBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋂ (A : LineBundleClass X) (_ : A.IsAmple), augmentedBaseLocusWith A ξ

/-- Definitional unfolding of `LineBundleClass.augmentedBaseLocus`. -/
theorem augmentedBaseLocus_def (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus ξ = ⋂ (A : LineBundleClass X) (_ : A.IsAmple), augmentedBaseLocusWith A ξ :=
  by rfl

/-- A point lies in $\mathbf{B}_+(\xi)$ iff it lies in $\mathbf{B}_{+,A}(\xi)$ for every ample
class $A \in \mathrm{Pic}(X)$. -/
@[grind =]
theorem mem_augmentedBaseLocus_iff {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {x : X} :
    x ∈ augmentedBaseLocus ξ ↔
      ∀ A : LineBundleClass X, A.IsAmple → x ∈ augmentedBaseLocusWith A ξ := Set.mem_iInter₂

/-- The intrinsic **diminished base locus** $\mathbf{B}_-(\xi) = \bigcup_{A \text{ ample}}
\mathbf{B}_{-,A}(\xi)$. -/
noncomputable def diminishedBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋃ (A : LineBundleClass X) (_ : A.IsAmple), diminishedBaseLocusWith A ξ

/-- Definitional unfolding of `LineBundleClass.diminishedBaseLocus`. -/
theorem diminishedBaseLocus_def (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocus ξ =
      ⋃ (A : LineBundleClass X) (_ : A.IsAmple), diminishedBaseLocusWith A ξ := by rfl

/-- A point lies in $\mathbf{B}_-(\xi)$ iff it lies in $\mathbf{B}_{-,A}(\xi)$ for some ample
class $A \in \mathrm{Pic}(X)$. -/
@[grind =]
theorem mem_diminishedBaseLocus_iff {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {x : X} :
    x ∈ diminishedBaseLocus ξ ↔
      ∃ A : LineBundleClass X, A.IsAmple ∧ x ∈ diminishedBaseLocusWith A ξ := by
  simp only [diminishedBaseLocus_def, Set.mem_iUnion, exists_prop]

private lemma exists_pos_pow_mul_inv_isSemiample (A₁ : LineBundleClass X) {A₂ : LineBundleClass X}
    (hA₂ : A₂.IsAmple) : ∃ N : ℕ, 0 < N ∧ (A₂ ^ N * A₁⁻¹).IsSemiample := by
  obtain ⟨F, hF⟩ := mk_surjective A₁⁻¹
  obtain ⟨N, hN, hgen⟩ := hA₂.exists_forall_ge_isGloballyGenerated F
  refine ⟨N, hN, isSemiample_iff_exists_isGloballyGenerated.mpr ⟨1, Nat.one_pos, fun E hE ↦ ?_⟩⟩
  rw [pow_one, ← hF] at hE; exact (hgen N le_rfl E hE).1

private lemma tmul_pow_mul_inv_eq (A₁ A₂ : LineBundleClass X) (N : ℕ) :
    (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A₂ ^ N * A₁⁻¹) =
      (N : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₂) - (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₁ := by
  rw [ofMul_mul, ofMul_pow, ofMul_inv, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ, sub_eq_add_neg]

private lemma augmentedBaseLocusWith_subset_of_isAmple (A₁ : LineBundleClass X)
    {A₂ : LineBundleClass X} (hA₂ : A₂.IsAmple) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocusWith A₁ ξ ⊆ augmentedBaseLocusWith A₂ ξ := by
  obtain ⟨N, hN, hC⟩ := exists_pos_pow_mul_inv_isSemiample A₁ hA₂
  intro x hx; refine mem_augmentedBaseLocusWith_iff.mpr fun ε hε ↦ ?_
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  let δ : ℚ := ε / (N : ℚ)
  have hδ : 0 < δ := div_pos hε hN_pos
  have hrel : ξ - δ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₁) =
      (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₂)) +
        δ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A₂ ^ N * A₁⁻¹)) := by
    rw [tmul_pow_mul_inv_eq, smul_sub, smul_smul, div_mul_cancel₀ ε hN_pos.ne']; abel
  have hmem := mem_augmentedBaseLocusWith_iff.mp hx δ hδ
  rw [hrel] at hmem
  rcases qStableBaseLocus_add_subset _ _ hmem with hx₂ | hxC
  · exact hx₂
  · rw [qStableBaseLocus_smul_of_pos hδ, hC.qStableBaseLocus_tmul_eq_empty] at hxC
    exact False.elim hxC

/-- **Polarization independence of the augmented base locus.** For any two ample classes
$A_1, A_2 \in \mathrm{Pic}(X)$, $\mathbf{B}_{+,A_1}(\xi) = \mathbf{B}_{+,A_2}(\xi)$. -/
theorem augmentedBaseLocusWith_eq_of_isAmple {A₁ A₂ : LineBundleClass X}
    (hA₁ : A₁.IsAmple) (hA₂ : A₂.IsAmple) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocusWith A₁ ξ = augmentedBaseLocusWith A₂ ξ :=
  Set.Subset.antisymm (augmentedBaseLocusWith_subset_of_isAmple A₁ hA₂ ξ)
    (augmentedBaseLocusWith_subset_of_isAmple A₂ hA₁ ξ)

/-- For every ample class $A \in \mathrm{Pic}(X)$, $\mathbf{B}_+(\xi) = \mathbf{B}_{+,A}(\xi)$. -/
theorem augmentedBaseLocus_eq_augmentedBaseLocusWith {A : LineBundleClass X} (hA : A.IsAmple)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus ξ = augmentedBaseLocusWith A ξ :=
  Set.Subset.antisymm (fun _ hx ↦ mem_augmentedBaseLocus_iff.mp hx A hA) <|
    Set.subset_iInter₂ fun _ hA' ↦ (augmentedBaseLocusWith_eq_of_isAmple hA hA' ξ).subset

private lemma diminishedBaseLocusWith_subset_of_isAmple (A₁ : LineBundleClass X)
    {A₂ : LineBundleClass X} (hA₂ : A₂.IsAmple) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocusWith A₂ ξ ⊆ diminishedBaseLocusWith A₁ ξ := by
  obtain ⟨N, hN, hC⟩ := exists_pos_pow_mul_inv_isSemiample A₁ hA₂
  intro x hx; obtain ⟨ε, hε, hmem⟩ := mem_diminishedBaseLocusWith_iff.mp hx
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  let δ : ℚ := ε / (N : ℚ)
  have hδ : 0 < δ := div_pos hε hN_pos
  have hrel : ξ + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₂) =
      (ξ + δ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₁)) +
        δ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A₂ ^ N * A₁⁻¹)) := by
    rw [tmul_pow_mul_inv_eq, smul_sub, smul_smul, div_mul_cancel₀ ε hN_pos.ne']; abel
  rw [hrel] at hmem
  rcases qStableBaseLocus_add_subset _ _ hmem with hx₁ | hxC
  · exact mem_diminishedBaseLocusWith_iff.mpr ⟨δ, hδ, hx₁⟩
  · rw [qStableBaseLocus_smul_of_pos hδ, hC.qStableBaseLocus_tmul_eq_empty] at hxC
    exact False.elim hxC

/-- **Polarization independence of the diminished base locus.** For any two ample classes
$A_1, A_2 \in \mathrm{Pic}(X)$, $\mathbf{B}_{-,A_1}(\xi) = \mathbf{B}_{-,A_2}(\xi)$. -/
theorem diminishedBaseLocusWith_eq_of_isAmple {A₁ A₂ : LineBundleClass X}
    (hA₁ : A₁.IsAmple) (hA₂ : A₂.IsAmple) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocusWith A₁ ξ = diminishedBaseLocusWith A₂ ξ :=
  Set.Subset.antisymm (diminishedBaseLocusWith_subset_of_isAmple A₂ hA₁ ξ)
    (diminishedBaseLocusWith_subset_of_isAmple A₁ hA₂ ξ)

/-- For every ample class $A \in \mathrm{Pic}(X)$, $\mathbf{B}_-(\xi) = \mathbf{B}_{-,A}(\xi)$. -/
theorem diminishedBaseLocus_eq_diminishedBaseLocusWith {A : LineBundleClass X} (hA : A.IsAmple)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocus ξ = diminishedBaseLocusWith A ξ :=
  Set.Subset.antisymm
    (Set.iUnion₂_subset fun _ hA' ↦ (diminishedBaseLocusWith_eq_of_isAmple hA' hA ξ).subset)
    (fun _ hx ↦ mem_diminishedBaseLocus_iff.mpr ⟨A, hA, hx⟩)

/-- The augmented base locus $\mathbf{B}_+(\xi)$ is Zariski closed in $X$. -/
theorem isClosed_augmentedBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsClosed (augmentedBaseLocus ξ) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_qStableBaseLocus _

/-- Positive rational scaling invariance of $\mathbf{B}_+$: $\mathbf{B}_+(q \xi) =
\mathbf{B}_+(\xi)$ for $q > 0$. -/
theorem augmentedBaseLocus_smul_of_pos {q : ℚ} (hq : 0 < q)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus (q • ξ) = augmentedBaseLocus ξ := by
  ext x; rw [mem_augmentedBaseLocus_iff, mem_augmentedBaseLocus_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_augmentedBaseLocusWith_iff, mem_augmentedBaseLocusWith_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have h1 := h (q * ε) (mul_pos hq hε)
    rwa [mul_smul, ← smul_sub, qStableBaseLocus_smul_of_pos hq] at h1
  · have h1 := h (ε / q) (div_pos hε hq)
    have hscale : q • (ξ - (ε / q) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) =
        q • ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ ε hq.ne']
    rwa [← qStableBaseLocus_smul_of_pos hq, hscale] at h1

/-- Positive rational scaling invariance of $\mathbf{B}_-$: $\mathbf{B}_-(q \xi) =
\mathbf{B}_-(\xi)$ for $q > 0$. -/
theorem diminishedBaseLocus_smul_of_pos {q : ℚ} (hq : 0 < q)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocus (q • ξ) = diminishedBaseLocus ξ := by
  ext x; rw [mem_diminishedBaseLocus_iff, mem_diminishedBaseLocus_iff]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [mem_diminishedBaseLocusWith_iff, mem_diminishedBaseLocusWith_iff]
  refine ⟨fun ⟨ε, hε, h1⟩ ↦ ?_, fun ⟨ε, hε, h1⟩ ↦ ⟨q * ε, mul_pos hq hε, ?_⟩⟩
  · have hscale : q • (ξ + (ε / q) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) =
        q • ξ + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ ε hq.ne']
    rw [← hscale, qStableBaseLocus_smul_of_pos hq] at h1
    exact ⟨ε / q, div_pos hε hq, h1⟩
  · rwa [mul_smul, ← smul_add, qStableBaseLocus_smul_of_pos hq]

/-- Subadditivity of $\mathbf{B}_+$: $\mathbf{B}_+(\xi + \eta) \subseteq \mathbf{B}_+(\xi) \cup
\mathbf{B}_+(\eta)$. -/
theorem augmentedBaseLocus_add_subset (ξ η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus (ξ + η) ⊆ augmentedBaseLocus ξ ∪ augmentedBaseLocus η := by
  by_cases hAmp : ∃ A : LineBundleClass X, A.IsAmple
  · obtain ⟨A, hA⟩ := hAmp
    rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA (ξ + η),
      augmentedBaseLocus_eq_augmentedBaseLocusWith hA ξ,
      augmentedBaseLocus_eq_augmentedBaseLocusWith hA η]
    intro x hx; by_contra hnot
    rw [Set.mem_union, not_or, mem_augmentedBaseLocusWith_iff,
      mem_augmentedBaseLocusWith_iff] at hnot
    push Not at hnot
    obtain ⟨⟨ε₁, hε₁, hx₁⟩, ⟨ε₂, hε₂, hx₂⟩⟩ := hnot
    have hmem := mem_augmentedBaseLocusWith_iff.mp hx (ε₁ + ε₂) (add_pos hε₁ hε₂)
    have hsplit : (ξ + η) - (ε₁ + ε₂) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (ξ - ε₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
          (η - ε₂ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by rw [add_smul]; abel
    rw [hsplit] at hmem
    exact (qStableBaseLocus_add_subset _ _ hmem).elim hx₁ hx₂
  · push Not at hAmp
    have huniv (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : augmentedBaseLocus ζ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦
        mem_augmentedBaseLocus_iff.mpr fun A hA ↦ False.elim (hAmp A hA)
    rw [huniv (ξ + η), huniv ξ, huniv η, Set.union_self]

/-- Subadditivity of $\mathbf{B}_-$: $\mathbf{B}_-(\xi + \eta) \subseteq \mathbf{B}_-(\xi) \cup
\mathbf{B}_-(\eta)$. -/
theorem diminishedBaseLocus_add_subset (ξ η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocus (ξ + η) ⊆ diminishedBaseLocus ξ ∪ diminishedBaseLocus η := by
  rintro x hx
  obtain ⟨A, hA, hmemA⟩ := mem_diminishedBaseLocus_iff.mp hx
  obtain ⟨ε, hε, hmem⟩ := mem_diminishedBaseLocusWith_iff.mp hmemA
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsplit : (ξ + η) + ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
      (ξ + (ε / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
        (η + (ε / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by
    have htwo : ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (ε / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) +
          (ε / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by rw [← add_smul, add_halves]
    rw [htwo]; abel
  rw [hsplit] at hmem
  rcases qStableBaseLocus_add_subset _ _ hmem with hxξ | hxη
  · exact Or.inl (mem_diminishedBaseLocus_iff.mpr
      ⟨A, hA, mem_diminishedBaseLocusWith_iff.mpr ⟨ε / 2, hε2, hxξ⟩⟩)
  · exact Or.inr (mem_diminishedBaseLocus_iff.mpr
      ⟨A, hA, mem_diminishedBaseLocusWith_iff.mpr ⟨ε / 2, hε2, hxη⟩⟩)

/-- Unconditionally on any scheme $X$, $\mathbf{B}_-(\xi) \subseteq \mathbf{B}(\xi)$. -/
theorem diminishedBaseLocus_subset_qStableBaseLocus
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    diminishedBaseLocus ξ ⊆ qStableBaseLocus ξ := by
  rintro x hx
  obtain ⟨A, hA, hmemA⟩ := mem_diminishedBaseLocus_iff.mp hx
  obtain ⟨ε, hε, hmem⟩ := mem_diminishedBaseLocusWith_iff.mp hmemA
  rcases qStableBaseLocus_add_subset ξ (ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) hmem with hxξ | hxA
  · exact hxξ
  · rw [qStableBaseLocus_smul_of_pos hε, hA.isSemiample.qStableBaseLocus_tmul_eq_empty] at hxA
    exact False.elim hxA

/-- Whenever $X$ carries an ample line-bundle class, $\mathbf{B}(\xi) \subseteq
\mathbf{B}_+(\xi)$. -/
theorem qStableBaseLocus_subset_augmentedBaseLocus
    (hAmp : ∃ A : LineBundleClass X, A.IsAmple)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus ξ ⊆ augmentedBaseLocus ξ := by
  obtain ⟨A, hA⟩ := hAmp
  rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA ξ]
  intro x hx; refine mem_augmentedBaseLocusWith_iff.mpr fun ε hε ↦ ?_
  have hdecomp : ξ = (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
      ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := (sub_add_cancel _ _).symm
  have hx' : x ∈ qStableBaseLocus ((ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
      ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := hdecomp ▸ hx
  rcases qStableBaseLocus_add_subset _ _ hx' with hx₁ | hxA
  · exact hx₁
  · rw [qStableBaseLocus_smul_of_pos hε, hA.isSemiample.qStableBaseLocus_tmul_eq_empty] at hxA
    exact False.elim hxA

/-- Every ample class $A \in \mathrm{Pic}(X)$ satisfies $\mathbf{B}_+(1 \otimes A) = \emptyset$. -/
theorem augmentedBaseLocus_tmul_of_isAmple {A : LineBundleClass X} (hA : A.IsAmple) :
    augmentedBaseLocus ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) = ∅ := by
  rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA]
  refine Set.subset_empty_iff.mp fun x hx ↦ ?_
  have hmem := mem_augmentedBaseLocusWith_iff.mp hx (1 / 2 : ℚ) (by norm_num)
  have hhalf : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A - (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
      (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by
    nth_rw 1 [← one_smul ℚ ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)]
    rw [← sub_smul]; norm_num
  rw [hhalf, qStableBaseLocus_smul_of_pos (by norm_num),
    hA.isSemiample.qStableBaseLocus_tmul_eq_empty] at hmem
  exact hmem

/-- Every ample class $A \in \mathrm{Pic}(X)$ satisfies $\mathbf{B}_-(1 \otimes A) = \emptyset$. -/
theorem diminishedBaseLocus_tmul_of_isAmple {A : LineBundleClass X} (hA : A.IsAmple) :
    diminishedBaseLocus ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) = ∅ :=
  Set.subset_empty_iff.mp <|
    (diminishedBaseLocus_subset_qStableBaseLocus _).trans
      ((qStableBaseLocus_subset_augmentedBaseLocus ⟨A, hA⟩ _).trans
        (augmentedBaseLocus_tmul_of_isAmple hA).subset)

end AsymptoticBaseLoci

end LineBundleClass

/-! ### Part 4: Strict Three-Tier Separation Witnesses on $\mathbb{P}^1_K$ -/

namespace projectiveLine

section BaseLocusWitnesses

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

local notation "ℒ" => fun d : ℤ ↦
  LineBundleClass.mk (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 d) inferInstance :
    InvertibleSheaf (projectiveLine K))

private lemma twistingClass_eq_zpow (d : ℤ) : ℒ d = (ℒ 1) ^ d :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin 2) ↦ coord K i.down) (fun i ↦ coord_mem K i.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) d

private lemma baseLocus_twistingClass_of_neg {d : ℤ} (hd : d < 0) :
    (ℒ d).baseLocus = Set.univ := by
  rw [LineBundleClass.baseLocus_mk]
  refine Set.eq_univ_iff_forall.mpr fun x ↦ InvertibleSheaf.mem_baseLocus_iff.mpr fun s ↦ ?_
  have hs0 : s = 0 :=
    TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hd (Pi.basisFun K (Fin 2)) s
  change x ∉ (Proj.twistingSheaf 𝒜 d).nonvanishingLocus s
  rw [hs0, Scheme.Modules.nonvanishingLocus_zero]; exact fun hx ↦ hx

private lemma stableBaseLocus_twistingClass_of_neg {d : ℤ} (hd : d < 0) :
    (ℒ d).stableBaseLocus = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦
    LineBundleClass.mem_stableBaseLocus_iff.mpr fun m hm ↦ ?_
  have hpow : (ℒ d) ^ m = ℒ (d * (m : ℤ)) := by
    rw [twistingClass_eq_zpow K d, twistingClass_eq_zpow K (d * (m : ℤ)), zpow_mul, zpow_natCast]
  rw [hpow, baseLocus_twistingClass_of_neg K (mul_neg_of_neg_of_pos hd (Int.natCast_pos.mpr hm))]
  exact Set.mem_univ x

/-- On $\mathbb{P}^1_K$, $\mathbf{B}_-(1 \otimes [\mathcal{O}(1)]) = \emptyset$. -/
@[simp]
theorem diminishedBaseLocus_twistingSheaf_one :
    LineBundleClass.diminishedBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) = ∅ :=
  LineBundleClass.diminishedBaseLocus_tmul_of_isAmple (isAmple_twistingSheaf_one K)

/-- On $\mathbb{P}^1_K$, $\mathbf{B}([\mathcal{O}(1)]) = \emptyset$. -/
@[simp]
theorem stableBaseLocus_twistingSheaf_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).stableBaseLocus = ∅ :=
  (isAmple_twistingSheaf_one K).stableBaseLocus_eq_empty

/-- On $\mathbb{P}^1_K$, $\mathbf{B}(1 \otimes [\mathcal{O}(1)]) = \emptyset$. -/
theorem qStableBaseLocus_twistingSheaf_one :
    LineBundleClass.qStableBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) = ∅ :=
  (isAmple_twistingSheaf_one K).isSemiample.qStableBaseLocus_tmul_eq_empty

/-- On $\mathbb{P}^1_K$, $\mathbf{B}_+(1 \otimes [\mathcal{O}(1)]) = \emptyset$. -/
@[simp]
theorem augmentedBaseLocus_twistingSheaf_one :
    LineBundleClass.augmentedBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) = ∅ :=
  LineBundleClass.augmentedBaseLocus_tmul_of_isAmple (isAmple_twistingSheaf_one K)

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}_-(0) = \emptyset$. -/
@[simp]
theorem diminishedBaseLocus_zero :
    LineBundleClass.diminishedBaseLocus
      (0 : ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) = ∅ :=
  Set.subset_empty_iff.mp <|
    (LineBundleClass.diminishedBaseLocus_subset_qStableBaseLocus 0).trans
      LineBundleClass.qStableBaseLocus_zero.subset

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}(0) = \emptyset$. -/
theorem qStableBaseLocus_zero :
    LineBundleClass.qStableBaseLocus
      (0 : ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) = ∅ :=
  LineBundleClass.qStableBaseLocus_zero

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}_+(0) = \mathbb{P}^1_K$: the trivial class
is semiample (`qStableBaseLocus = ∅`) yet not big (`augmentedBaseLocus = Set.univ`). -/
@[simp]
theorem augmentedBaseLocus_zero :
    LineBundleClass.augmentedBaseLocus
      (0 : ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) = Set.univ := by
  rw [LineBundleClass.augmentedBaseLocus_eq_augmentedBaseLocusWith (isAmple_twistingSheaf_one K)]
  refine Set.eq_univ_iff_forall.mpr fun x ↦
    LineBundleClass.mem_augmentedBaseLocusWith_iff.mpr fun ε hε ↦ ?_
  have hnum : 0 < ε.num := Rat.num_pos.mpr hε
  have hclear : ε.den • ((0 : ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) -
      ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ 1))) = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ (-ε.num)) := by
    have hmul : (ε.den : ℚ) * ε = ε.num • (1 : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num, zsmul_one]
    rw [zero_sub, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, hmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_neg, ← neg_zsmul,
      ← ofMul_zpow, ← twistingClass_eq_zpow K (-ε.num)]
  rw [LineBundleClass.qStableBaseLocus_eq_of_nsmul_eq ε.pos hclear,
    stableBaseLocus_twistingClass_of_neg K (neg_neg_of_pos hnum)]
  exact Set.mem_univ x

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}_-(1 \otimes [\mathcal{O}(-1)]) =
\mathbb{P}^1_K$. -/
@[simp]
theorem diminishedBaseLocus_twistingSheaf_neg_one :
    LineBundleClass.diminishedBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) =
      Set.univ := by
  rw [LineBundleClass.diminishedBaseLocus_eq_diminishedBaseLocusWith (isAmple_twistingSheaf_one K)]
  refine Set.eq_univ_iff_forall.mpr fun x ↦
    LineBundleClass.mem_diminishedBaseLocusWith_iff.mpr ⟨(1 / 2 : ℚ), by norm_num, ?_⟩
  have hclear : (2 : ℕ) • (((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ (-1))) +
      (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ 1))) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ (-1)) := by
    have hinv : ℒ (-1) = (ℒ 1)⁻¹ := by rw [twistingClass_eq_zpow K (-1), zpow_neg_one]
    have h2 : (2 : ℕ) • ((1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ 1))) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (ℒ 1) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num
    rw [smul_add, h2, hinv, ofMul_inv, TensorProduct.tmul_neg, two_nsmul, add_assoc,
      neg_add_cancel, add_zero]
  rw [LineBundleClass.qStableBaseLocus_eq_of_nsmul_eq (by decide) hclear,
    stableBaseLocus_twistingClass_of_neg K (by norm_num)]
  exact Set.mem_univ x

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}([\mathcal{O}(-1)]) = \mathbb{P}^1_K$. -/
@[simp]
theorem stableBaseLocus_twistingSheaf_neg_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).stableBaseLocus = Set.univ :=
  stableBaseLocus_twistingClass_of_neg K (by norm_num)

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}(1 \otimes [\mathcal{O}(-1)]) =
\mathbb{P}^1_K$. -/
theorem qStableBaseLocus_twistingSheaf_neg_one :
    LineBundleClass.qStableBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) =
      Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← diminishedBaseLocus_twistingSheaf_neg_one K]
  exact LineBundleClass.diminishedBaseLocus_subset_qStableBaseLocus _

/-- On $\mathbb{P}^1_K$ over any field $K$, $\mathbf{B}_+(1 \otimes [\mathcal{O}(-1)]) =
\mathbb{P}^1_K$. -/
@[simp]
theorem augmentedBaseLocus_twistingSheaf_neg_one :
    LineBundleClass.augmentedBaseLocus
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) =
      Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← qStableBaseLocus_twistingSheaf_neg_one K]
  exact LineBundleClass.qStableBaseLocus_subset_augmentedBaseLocus
    ⟨_, isAmple_twistingSheaf_one K⟩ _

/-- On $\mathbb{P}^1_K$ over any field $K$, $[\mathcal{O}(-1)]$ is not semiample. -/
theorem not_isSemiample_twistingSheaf_neg_one :
    ¬ (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).IsSemiample := fun h ↦
  Set.univ_nonempty.ne_empty
    ((stableBaseLocus_twistingClass_of_neg K (by norm_num)).symm.trans h.stableBaseLocus_eq_empty)

/-- Positive non-vacuity witness on $\mathbb{P}^1_{\mathbb{Q}}$: $1 = [\mathcal{O}(0)] \in
\mathrm{Pic}(\mathbb{P}^1_{\mathbb{Q}})$ is semiample (and non-ample). -/
theorem exists_isSemiample_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), a.IsSemiample ∧ ¬ a.IsAmple :=
  ⟨1, LineBundleClass.IsSemiample.one, not_isAmple_one ℚ⟩

/-- Negative non-tautology witness on $\mathbb{P}^1_{\mathbb{Q}}$: $[\mathcal{O}(-1)] \in
\mathrm{Pic}(\mathbb{P}^1_{\mathbb{Q}})$ is not semiample. -/
theorem exists_not_isSemiample_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), ¬ a.IsSemiample :=
  ⟨LineBundleClass.mk
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) (-1), inferInstance⟩,
    not_isSemiample_twistingSheaf_neg_one ℚ⟩

end BaseLocusWitnesses

end projectiveLine

end TauCeti.AlgebraicGeometry

end
