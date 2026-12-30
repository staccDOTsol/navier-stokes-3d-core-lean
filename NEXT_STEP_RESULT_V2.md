# A sharp strain–vorticity volume bound

**15 public theorems verified in Lean 4.37.1.** The one new public theorem is [`ns3d_strain_vorticity_eigenframe_sharp`](NavierStokes3DCore.lean#L764). It bounds the volume spanned by vorticity and its first two strain images. Both the leading coefficient and the coefficient of the correction are optimal.

## Statement

Let $A_{ij}=\partial_j u_i$ with $\operatorname{tr}A=0$. Compute every quantity from this one matrix. Use twice the strain $B=A+A^{\mathsf T}$ to keep the formulas integral. Put

$$
\begin{aligned}
w&=(A_{32}-A_{23},\, A_{13}-A_{31},\, A_{21}-A_{12}), &
W&=|w|^2,\\
v&=Bw,\qquad u=Bv, &
K&=(w\times v)\cdot u,\\
c&=2\|A\|_F^2-W=\tfrac12\|B\|_F^2, &
d&=\det B,\qquad \Delta=4c^3-27d^2,\\
T&=w\cdot v, &
H&=2cW-3|v|^2.
\end{aligned}
$$

Here $u$ denotes the second strain image. The cubic $\det(tI-B)=t^3-ct-d$ has discriminant $\Delta$. Lean proves $F=3c^2T^2+9dTH+cH^2\ge0$ and the two sharp bounds

$$
\boxed{27K^2\le\Delta W^3,\qquad 27K^2+WF\le\Delta W^3.}
$$

| Equality | Necessary and sufficient condition proved in Lean |
|---|---|
| $27K^2=\Delta W^3$ | $\Delta=0$ or $T=H=0$ |
| $27K^2+WF=\Delta W^3$ | $\Delta=0$, or $T=H=0$, or $w\times v=0$ |

The theorem works over any linearly ordered commutative ring using Lean's built-in classes. The only matrix hypothesis is zero trace. At zero curl both equalities hold. The proof uses no division or spectral assumptions.

### What this measures over the reals

In an orthonormal eigenbasis of $B$, write $\lambda_i$ for the eigenvalues and $x_i$ for the squared components of $w$. Factoring the three rows of $[w,Bw,B^2w]$ in that basis gives

$$
K^2=\Delta x_1x_2x_3,\qquad
\Delta=\prod_{i<j}(\lambda_i-\lambda_j)^2.
$$

When the eigenvalues are distinct, $T=H=0$ means $x_1=x_2=x_3=W/3$. Indeed,
$(3\lambda_i^2-c)(3x_i-W)=3\lambda_i T-H$ and $3\lambda_i^2-c$ is the product of the two gaps from $\lambda_i$. Conversely, equal squared components give $T=H=0$ by summing the eigenvalues and their squares. For nonzero curl the extra equality case in the corrected bound is alignment with a single principal axis. This eigenbasis interpretation explains the ring identities. The formal proof below works directly in coordinates.

## Why the previous estimate cannot recover the volume

The [previous theorem](NavierStokes3DCore.lean#L485) uses $G=\|A\|_F^2$, $W$, $P=w\cdot Aw$ and $L=|w\times Aw|^2$. The [comparison in Lean](NavierStokes3DCore.lean#L883) checks two trace-free integer matrices

$$
A_1=\begin{pmatrix}-1&0&2\\2&-1&2\\2&2&2\end{pmatrix},
\qquad
A_2=\begin{pmatrix}0&-1&2\\1&-2&2\\2&2&2\end{pmatrix}.
$$

Both give $(G,W,P,L)=(26,4,8,128)$, with $w=(0,0,2)$ and $Aw=(4,4,4)$. Their new invariants differ.

| Gradient | $\Delta$ | $K$ | $27K^2$ | $WF$ | Remaining gap |
|---|---:|---:|---:|---:|---:|
| $A_1$ | 0 | 0 | 0 | 0 | 0 |
| $A_2$ | 331,776 | −512 | 7,077,888 | 7,077,888 | 7,077,888 |

The second case has a strict bound even after adding the correction. In the first, $T=16$ and $H=-192$, so the repeated-eigenvalue exception matters.

## Proof and sharpness

The [moment identities](NavierStokes3DCore.lean#L607) give $w\cdot u=|v|^2$, $v\cdot u=cT+dW$ and $|u|^2=c|v|^2+dT$. Define $C=T(3B^2-2cI)+HB$ and $r=Cw$. The [column calculation](NavierStokes3DCore.lean#L624) and the [Gram determinant calculation](NavierStokes3DCore.lean#L650) give two exact identities

$$
2F=\sum_{i=1}^3|Ce_i|^2,\qquad
\Delta W^3-27K^2=WF+3|r|^2.
$$

These identities prove nonnegativity even when the mixed term $9dTH$ is negative. Corrected equality is equivalent to $r=0$. If $K\ne0$, dotting $r$ with $w\times v$ and $u\times w$ gives $3TK$ and $HK$, forcing both moments to vanish. For $K=0$ and $W\ne0$, corrected equality gives $F=\Delta W^2$. The [second residual identity](NavierStokes3DCore.lean#L665)

$$
3\Delta |w\times v|^2
=2c(\Delta W^2-F)-6c^2 r\cdot v+27d\, r\cdot u
$$

then forces alignment when $\Delta\ne0$. Conversely, writing $n=w\times v$ gives $r=3B(n\times v)+2c(n\times w)$, which vanishes for $n=0$. The case $\Delta=0$ follows from the nonnegative terms in the gap identity. The uncorrected equality also requires $WF=0$.

Two [kernel-checked witnesses](NavierStokes3DCore.lean#L855) have the same $B=\operatorname{diag}(2,4,-6)$ and $\Delta=25{,}600$. Their full gradients, given by rows, show that both coefficients are sharp even for the gradient's own curl.

| $A$ | $K$ | $27K^2$ | $WF$ | $\Delta W^3$ |
|---|---:|---:|---:|---:|
| `(1,−1,1) (1,2,−1) (−1,1,−3)` | 1,280 | 44,236,800 | 0 | 44,236,800 |
| `(1,−1,0) (1,2,0) (0,0,−3)` | 0 | 0 | 1,638,400 | 1,638,400 |

Increasing 27 fails on the first gradient. Increasing the multiplier of $WF$ above 1 fails on the second.

## Local verification on 2026-12-30

Both direct file checks exited 0 with empty diagnostics. The workspace and `repo/` copies of the source and this report are byte-identical. The repository manifest covers the updated source, README and report along with the unchanged repository files.

| Check | Result |
|---|---|
| Toolchain | Lean 4.37.1, `arm64-apple-darwin24.6.0`, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Source | 1,556 lines, 69,770 bytes |
| Source SHA-256 | `dec19d850c5666f748cdbc968d0dc620f93578f0051188c62b4649fad7e1dccd` |
| Public proofs | 15 total, 14 existing statements and proofs preserved, one added |
| Axiom audit | All 15 public and 51 private theorems within the allowed set. The previous 14 public axiom reports matched the baseline exactly. |
| Source scan outside comments | Zero `import`, `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`, `implemented_by`, `set_option` or `opaque` |
| Extra Lean checks via stdin | Applied the equality criteria to balanced, aligned, repeated-spectrum and zero-curl gradients. Checked all three positive contributions for $A_2$ by exact reduction. |
| Temporary disk | Scratch directory under 1 MiB, below the 50 MB limit. No package installation, Lake build or `.olean` output. |

The previous working file had SHA-256 `a4c347e02a479179d5115a7c4cb055f8f401f6a3bca960e6bd8c4ed6eb76566b`. The update makes `Mat3.twiceStrain` public and adds `Mat3.det`, 12 private proof lemmas and three anonymous checks. The new theorem's exact audit line is

```text
'NavierStokes3DCore.ns3d_strain_vorticity_eigenframe_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run the following in either source directory to reproduce the file check and axiom audit.

```sh
f=NavierStokes3DCore.lean
lean -DautoImplicit=false -DwarningAsError=true "$f"
{
  cat "$f"
  echo 'namespace NavierStokes3DCore'
  awk '/^theorem / {print "#print axioms " $2}' "$f"
  awk '/^private theorem / {print "#print axioms " $3}' "$f"
  echo '#check ns3d_strain_vorticity_eigenframe_sharp'
  echo 'end NavierStokes3DCore'
} | lean -DautoImplicit=false -DwarningAsError=true --stdin
```

From the workspace root, verify synchronization and the repository checksums.

```sh
cmp NavierStokes3DCore.lean repo/NavierStokes3DCore.lean
cmp NEXT_STEP_RESULT_V2.md repo/NEXT_STEP_RESULT_V2.md
(cd repo && shasum -a 256 -c SHA256SUMS.txt)
```

**Scope.** This is a new pointwise algebraic result in this core. It makes no claim of priority in the literature and gives no proof of global regularity for the Navier–Stokes PDE. All changes stayed local. No commit or push was made.
