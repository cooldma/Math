# input: klint output lines "x w d=D ... P=c0,c1,..."; output: x w mu
{ d=0; P=""; for(i=1;i<=NF;i++){ if($i ~ /^d=/) d=substr($i,3)+0; if($i ~ /^P=/) P=substr($i,3) }
  n=split(P,c,","); k=(d-1)/2+1; mu=(k<=n)?c[k]:0; print $1, $2, mu }
