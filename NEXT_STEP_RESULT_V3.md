# V3 · Sharp range of cubic strain at fixed vortex stretching

**16/16 public theorems verified in Lean 4.37.1.** The one new public theorem is [`ns3d_cubic_strain_stretching_sharp`](NavierStokes3DCore.lean#L951). It gives both endpoints of the possible cubic strain at fixed gradient energy, squared curl, vortex stretching and squared tilting. A [private converse](NavierStokes3DCore.lean#L1083) proves that every value between the endpoints occurs when the curl is nonzero, over ordered fields with square roots of nonnegative elements.

For example, at $(G,W,P,L)=(24,4,8,64)$ the exact real range is **$-30\le\operatorname{tr}(S^3)\le18$**. The stretching is positive throughout, even as the cubic strain changes sign.

## Pointwise theorem

Take one trace-free gradient $A_{ij}=\partial_j u_i$. Its curl, strain and all the data below come from that same matrix. Use $B=A+A^{\mathsf T}$ to keep the polynomial statement integral. Over the reals the usual strain is $S=B/2$.

$$
\begin{aligned}
w&=(A_{32}-A_{23},\,A_{13}-A_{31},\,A_{21}-A_{12}),\\
G&=\|A\|_F^2,\qquad W=|w|^2,\qquad c=2G-W,\\
P&=w\cdot Aw,\qquad L=|w\times Aw|^2,\qquad D=cW^2-3P^2-4L,\\
C&=\operatorname{tr}(B^3),\qquad K=(w\times Bw)\cdot B^2w,\\
M&=CW^3+6P(cW^2-4P^2-6L).
\end{aligned}
$$

Lean proves $D\ge0$ and the sharp bound with its exact remainder

$$
\boxed{M^2\le144L^2D,\qquad 144L^2D-M^2=9W^3K^2.}
$$

**Equality holds if and only if $K=0$.** Over the reals this means $w,Bw,B^2w$ are linearly dependent. The public proof works over a linearly ordered commutative ring. Zero trace is its only matrix hypothesis.

For $W>0$ over the reals, put $Q=6P(cW^2-4P^2-6L)$. Since $C=8\operatorname{tr}(S^3)$, the interval is

$$
\frac{-Q-12L\sqrt D}{8W^3}
\le \operatorname{tr}(S^3) \le
\frac{-Q+12L\sqrt D}{8W^3}.
$$

If $L=0$ or $D=0$ the interval is a single point. If $W=0$, then $w=0$, so the polynomial bound is an equality and gives no restriction on $C$. No division by $W$ occurs in the public proof.

## From the volume to the cubic

The gap in the [earlier corrected stretching estimate](NavierStokes3DCore.lean#L485) is $27D$, so $D\ge0$. [V2](NEXT_STEP_RESULT_V2.md) bounds the volume $K$ using the strain discriminant. V3 fixes $(G,W,P,L)$ and solves for the range of the cubic. In the two endpoint gradients below, both V2 volume bounds are strict while the V3 bound is exact.

Write $v=Bw$, $u=Bv$, $d=\det B$, $T=w\cdot v$ and $N=|w\times v|^2$. The [strain moment identities](NavierStokes3DCore.lean#L607) give

$$
w\cdot u=|v|^2,\qquad v\cdot u=cT+dW,\qquad |u|^2=c|v|^2+dT.
$$

The [square completion](NavierStokes3DCore.lean#L920) substitutes these moments into the Gram determinant of $w,v,u$ and uses $N=W|v|^2-T^2$. This gives

$$
\big[2dW^3+T(2cW^2-2T^2-3N)\big]^2+4W^3K^2
=N^2(4cW^2-3T^2-4N).
$$

[`Mat3.traceCube`](NavierStokes3DCore.lean#L906) computes the actual trace by contracting each row of $B$ with $B$ applied to the corresponding column. Lean verifies $C=3d$ for this trace-free strain, and [checks](NavierStokes3DCore.lean#L934) $T=2P$ and $N=4L$ using $Bw=2Aw$. Substitution yields the stated remainder. If it vanishes, either $W\ne0$ and cancellation gives $K=0$, or $W=0$ and the zero curl gives $K=0$ directly.

## Why the entire interval is sharp

The [parametric calculation](NavierStokes3DCore.lean#L1021) uses

$$
A=\begin{pmatrix}
2a & b & 0\\
b & -a+x & y-z\\
0 & y+z & -a-x
\end{pmatrix},
\qquad w=(2z,0,0).
$$

It gives $W=4z^2$, $P=2aW$, $L=b^2W^2$ and

$$
D=4W^2(x^2+y^2),\qquad M=24LWx,\qquad K=64b^2z^3y.
$$

For any $G,W,P,L,C$ with $W>0$, $L\ge0$, $D\ge0$ and $M^2\le144L^2D$, the converse constructs a trace-free gradient realizing **all five** values. It assumes a linearly ordered field and explicitly asks that every nonnegative element have a square root. These assumptions are local to the construction.

First choose $2z$, $2Wa$ and $Wb$ to equal a square root of $W$, the prescribed $P$ and a square root of $L$, respectively. The [circle argument](NavierStokes3DCore.lean#L1052) chooses $t$ with $12Lt=M$ and $t^2\le D$. When $L=0$ the bound forces $M=0$ and $t=0$ works. Set $2Wx=t$ and take $2Wy$ to be a square root of $D-t^2$. Matching $D$ then recovers $G$, and matching $M$ recovers $C$, by cancellation of powers of $W$.

### Exact integer witnesses

The [kernel-checked examples](NavierStokes3DCore.lean#L1135) use $(a,b,z)=(1,2,1)$ and $x^2+y^2=4$. All three have $w=(2,0,0)$, $Aw=(4,4,0)$, $(G,W,P,L)=(24,4,8,64)$, $c=44$ and $D=256$.

| Position | $(x,y)$ | $C$ | $\operatorname{tr}(S^3)$ | $M$ | $K$ |
|---|---:|---:|---:|---:|---:|
| Lower endpoint | $(-2,0)$ | −240 | −30 | −12,288 | 0 |
| Midpoint | $(0,2)$ | −48 | −6 | 0 | 512 |
| Upper endpoint | $(2,0)$ | 144 | 18 | 12,288 | 0 |

Here $M=64C+3072$ and $144L^2D=12{,}288^2>0$. Either endpoint rules out a smaller coefficient than 144. The midpoint gives $9W^3K^2=12{,}288^2$, so the full remainder cannot be increased. At each endpoint the strain discriminant $4c^3-3C^2$ is positive, $T=16$ and $N=256$. These values exclude every V2 equality case.

## Local verification · 2026-12-30

| Check | Result |
|---|---|
| Lean | 4.37.1, `arm64-apple-darwin24.6.0`, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Direct file checks | Exit 0 with empty diagnostics in both the workspace and `repo/`, with auto-implicit variables disabled and warnings treated as errors |
| Source | 1,808 lines, 79,810 bytes, SHA-256 `0d129d2cc195a164b95fbfca96eaf04517e15ed2b7a6db14369a96e43b3364af` |
| V2 preservation | V2 SHA-256 `dec19d850c5666f748cdbc968d0dc620f93578f0051188c62b4649fad7e1dccd`. All earlier declarations and proofs preserved byte for byte. All 66 earlier axiom reports match. |
| Public proofs | 16 total. Six use no axioms, four use only `propext` and six use the standard three. |
| Private proofs | 58 total. Twenty use no axioms, one uses only `propext` and 37 use the standard three. |
| Source scan outside comments | Zero occurrences of `import`, `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`, `implemented_by`, `set_option` or `opaque` |
| Additional Lean checks via stdin | Applied the equality criterion to both endpoints, the strict midpoint, zero curl, aligned curl and nonzero tilt with $D=0$. Checked an interior case with $M=18{,}432$ and $K=1{,}024$. |
| Independent arithmetic check | Enumerated all $3^8=6{,}561$ choices for the first eight row-major entries in $\{-1,0,1\}$ and set $A_{33}=-A_{11}-A_{22}$. Exact integer matrix multiplication confirmed 4,752 strict and 1,809 equality cases. |
| Temporary disk | Dedicated scratch directory below 1 MiB, within the 50 MB limit. No installation, Lake build or `.olean` output. |

The public theorem's axiom report is

```text
'NavierStokes3DCore.ns3d_cubic_strain_stretching_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run the following from the workspace root to check both files, compare the copies and verify the repository manifest.

```sh
set -e
f=NavierStokes3DCore.lean
lean --version
lean -DautoImplicit=false -DwarningAsError=true "$f"
(cd repo && lean -DautoImplicit=false -DwarningAsError=true "$f")
cmp "$f" "repo/$f"
cmp NEXT_STEP_RESULT_V3.md repo/NEXT_STEP_RESULT_V3.md
(cd repo && shasum -a 256 -c SHA256SUMS.txt)
```

Run the axiom audit from either source directory. Appending the commands to the same input keeps the private sharpness proof available for inspection.

```sh
f=NavierStokes3DCore.lean
{
  cat "$f"
  echo 'namespace NavierStokes3DCore'
  awk '/^theorem / {print "#print axioms " $2}
       /^private theorem / {print "#print axioms " $3}' "$f"
  echo '#check ns3d_cubic_strain_stretching_sharp'
  echo '#check cubic_strain_attainment'
  echo 'end NavierStokes3DCore'
} | lean -DautoImplicit=false -DwarningAsError=true --stdin
```

**Scope.** This is new pointwise algebra in this core. It makes no claim of priority in the literature or of a solution to the Navier–Stokes global regularity problem. All changes stayed local. No commit or push was made.
